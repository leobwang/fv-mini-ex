/* Guide for H008 (Dutch national flag).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/02_arrays_search_sort_partition/H008_dutch_flag/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny H008` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no colors, no partition).
Assumed: Dafny basics (methods, `requires`/`ensures`, `while` loops with invariants, arrays,
`modifies`, `old`, sequences and slices).
*/
module H008Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A traffic light has three states. A datatype whose constructors take no arguments is an
  // enumeration: every Light is exactly one of the three.
  datatype Light = Green | Yellow | Off

  // ==== Part R ===============================================================================

  // R1 · a datatype and a case split on it. `match e case K => …` (or `if e == K … else …`)
  // changes the CONTEXT of each branch: in case K the verifier knows e == K (also written e.K?).
  // The enumeration is exhaustive, so after ruling out two states the third is known.
  method R1_cases(v: array<Light>, i: int)
    requires 0 <= i < v.Length
    modifies v
    ensures v[i] != Yellow
  {
    // ? assert v[i] != Green && v[i] != Yellow ==> v[i] == Off;
    match v[i]
    case Green =>
      // ? assert v[i].Green?;
    case Yellow =>
      v[i] := Off;          // ◀ R1
    case Off =>
      // ? assert v[i] == Off;
  }

  // R2 · a parallel assignment `x, y, z := e1, e2, e3` changes the CONTEXT all at once: every
  // right-hand side is evaluated BEFORE anything is written. So a rotation (or a swap) needs no
  // temporary. Cells that are not written keep their values.
  method R2_rotate(v: array<int>)
    requires v.Length >= 3
    modifies v
    ensures v[0] == old(v[1]) && v[1] == old(v[2]) && v[2] == old(v[0])
  {
    v[0], v[1], v[2] := v[1], v[2], v[0];   // ◀ R2
    // ? assert v[2] == old(v[0]);
    // ? assert v.Length == 3 || v[3] == old(v[3]);
  }

  // R3 · `invariant multiset(v[..]) == multiset(old(v[..]))` changes the GOAL LIST: the loop must
  // keep the array a permutation of its starting contents. The verifier sees by itself that one
  // swap leaves the multiset of a sequence unchanged, so the invariant is kept with no extra step;
  // but without the invariant it forgets the permutation fact at the loop. A plain write is not a
  // swap and breaks it.
  method R3_perm(v: array<int>)
    requires v.Length > 0
    modifies v
    ensures multiset(v[..]) == multiset(old(v[..]))
  {
    for i := 1 to v.Length
      invariant multiset(v[..]) == multiset(old(v[..]))   // ◀ R3
    {
      v[i - 1], v[i] := v[i], v[i - 1];
      // ? assert multiset(v[..]) == multiset(old(v[..]));
      // ? v[i - 1] := v[i];
    }
  }

  // R4 · zones. Boundaries lo <= hi split the array into a finished left zone [0, lo), an unknown
  // middle [lo, hi) and a finished right zone [hi, v.Length). The invariants change the GOAL LIST:
  // one ordering invariant for the boundaries (without it every v[k] in the other invariants may be
  // out of range), and one forall per finished zone. The unknown zone needs no invariant. After the
  // loop, ordering + negated guard give lo == hi: the unknown zone is empty.
  method R4_zones(v: array<int>)
    modifies v
    ensures forall k :: 0 <= k < v.Length ==> v[k] == 1 || v[k] == 2
  {
    var lo, hi := 0, v.Length;
    while lo < hi
      invariant 0 <= lo <= hi <= v.Length                       // ◀ R4
      invariant forall k :: 0 <= k < lo ==> v[k] == 1           // ◀ R4
      invariant forall k :: hi <= k < v.Length ==> v[k] == 2    // ◀ R4
    {
      if v[lo] > 0 {
        v[lo] := 1;
        lo := lo + 1;
      } else {
        hi := hi - 1;
        v[hi] := 2;
      }
    }
    // ? assert lo == hi;
  }

  // ==== Part W ===============================================================================

  // W1 · R4 + R2 + R3: reverse an array in place. Two boundaries close in from both ends; the
  // finished zones [0, i) and [j, v.Length) hold their reversed values, the middle [i, j) is
  // untouched. Each pass swaps the two ends of the middle with one parallel assignment (R2), so the
  // multiset invariant (R3) is kept by itself.
  method W1_reverse(v: array<int>)
    modifies v
    ensures multiset(v[..]) == multiset(old(v[..]))
    ensures forall k :: 0 <= k < v.Length ==> v[k] == old(v[v.Length - 1 - k])
  {
    var i, j := 0, v.Length;
    while i + 1 < j
      invariant 0 <= i <= j <= v.Length && i + j == v.Length                     // ◀ W1
      invariant forall k :: 0 <= k < i ==> v[k] == old(v[v.Length - 1 - k])      // ◀ W1
      invariant forall k :: j <= k < v.Length ==> v[k] == old(v[v.Length - 1 - k])  // ◀ W1
      invariant forall k :: i <= k < j ==> v[k] == old(v[k])                     // ◀ W1
      invariant multiset(v[..]) == multiset(old(v[..]))                          // ◀ W1
    {
      v[i], v[j - 1] := v[j - 1], v[i];
      i, j := i + 1, j - 1;
    }
    // ? assert j - i <= 1;
  }
}
