/* Guide for M029 (Partition evens first).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/02_arrays_search_sort_partition/M029_partition_evens/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M029` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no parity, no partition).
Assumed: Dafny basics (methods, `requires`/`ensures`, `for` loops with invariants, arrays,
`modifies`, `old`, sequences and slices).
*/
module M029Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // M3(x): x is a multiple of 3. R3 tracks a zone of multiples of 3.
  predicate M3(x: int) { x % 3 == 0 }

  // ==== Part R ===============================================================================

  // R1 · a parallel assignment `v[i], v[j] := v[j], v[i]` changes the CONTEXT all at once: both
  // right-hand sides are read BEFORE anything is written, so a swap needs no temporary. Cells that
  // are not written keep their values. i == j is allowed (both sides write the same value): then
  // the swap changes nothing.
  method R1_swap(v: array<int>, i: int, j: int)
    requires 0 <= i < v.Length && 0 <= j < v.Length
    modifies v
    ensures v[i] == old(v[j]) && v[j] == old(v[i])
  {
    v[i], v[j] := v[j], v[i];   // ◀ R1
    // ? assert v[i] == old(v[i]);
    // ? assert i == j ==> v[i] == old(v[i]);
    // ? assert forall p :: 0 <= p < v.Length && p != i && p != j ==> v[p] == old(v[p]);
  }

  // R2 · `invariant multiset(v[..]) == multiset(old(v[..]))` changes the GOAL LIST: every pass must
  // keep the array a permutation of its starting contents. The verifier sees by itself that one
  // swap leaves the multiset unchanged, so the invariant needs no extra step; without the
  // invariant it forgets the permutation fact at the loop. A plain write is not a swap and breaks it.
  method R2_perm(v: array<int>)
    requires v.Length > 0
    modifies v
    ensures multiset(v[..]) == multiset(old(v[..]))
  {
    for i := 1 to v.Length
      invariant multiset(v[..]) == multiset(old(v[..]))   // ◀ R2
    {
      v[0], v[i] := v[i], v[0];
      // ? assert multiset(v[..]) == multiset(old(v[..]));
      // ? v[0] := v[i];
    }
  }

  // R3 · a zone whose BOTH ends move. s marks the start of the trailing run of multiples of 3 in
  // the scanned part [0, i). The invariants change the GOAL LIST: one for the order of the
  // boundaries (without it, v[s - 1] may be out of range), one forall for the zone [s, i), and one
  // for what lies just before it. When the scan meets a non-multiple, s jumps to i + 1 and the
  // zone [i + 1, i + 1) is empty, so the forall holds trivially.
  // M3 uses `%`: Dafny's `x % m` (m > 0) is always in 0 .. m - 1, also for negative x.
  method R3_run(v: array<int>) returns (s: int)
    ensures 0 <= s <= v.Length
    ensures forall p :: s <= p < v.Length ==> M3(v[p])
    ensures s == 0 || !M3(v[s - 1])
  {
    s := 0;
    for i := 0 to v.Length
      invariant 0 <= s <= i                          // ◀ R3
      invariant forall p :: s <= p < i ==> M3(v[p])  // ◀ R3
      invariant s == 0 || !M3(v[s - 1])              // ◀ R3
    {
      if !M3(v[i]) { s := i + 1; }
      // ? assert forall p :: s <= p < i + 1 ==> M3(v[p]);
    }
    // ? assert (-7) % 3 == 2;
    // ? assert M3(-6) && !M3(-7);
  }

  // ==== Part W ===============================================================================

  // W1 · R3 + R2 + R1: one bubble pass moves the maximum to the end. The zone [0, i] holds
  // elements at most v[i] (R3-style forall); when v[i] > v[i + 1], one swap (R1) carries the larger
  // value forward and keeps the zone true for i + 1; the multiset invariant (R2) needs no help.
  method W1_max_to_end(v: array<int>)
    requires v.Length > 0
    modifies v
    ensures forall p :: 0 <= p < v.Length ==> v[p] <= v[v.Length - 1]
    ensures multiset(v[..]) == multiset(old(v[..]))
  {
    for i := 0 to v.Length - 1
      invariant forall p :: 0 <= p <= i ==> v[p] <= v[i]   // ◀ W1
      invariant multiset(v[..]) == multiset(old(v[..]))    // ◀ W1
    {
      if v[i] > v[i + 1] {
        v[i], v[i + 1] := v[i + 1], v[i];                  // ◀ W1
      }
      // ? assert v[i] <= v[i + 1];
    }
  }
}
