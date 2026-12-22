/* Guide for M256 (fsck pass 5: rebuild and compare the bitmap).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/21_file_systems/M256_fsck_bitmap_pass/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny M256` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no inodes, no block lists,
no list of lists).
Assumed: Dafny basics (methods, `requires`/`ensures`, `while` and `for` loops, arrays, sequences
and slices, `x in s` on sequences).
*/
module M256Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A shop's shelves: shelves[k] is the list of item codes on shelf k (a seq of seqs).
  // A row of lamps: lamps[x] is true when lamp x is on (an array<bool>).
  // A locker room with n lockers: keys is the log of locker keys handed out, in order.

  // ==== Part R ===============================================================================

  // R1 · `b := new bool[n](_ => false)` changes the CONTEXT: b is fresh (so it differs from every
  // array the method was given), b.Length == n, and every cell is false. The part in parentheses
  // is an initializer, a function from the index to the cell's value. Without it the cells of a
  // new array<bool> hold values the verifier knows nothing about.
  method R1_new(n: nat) returns (b: array<bool>)
    requires n > 0
    ensures fresh(b) && b.Length == n
    ensures forall x: nat :: x < n ==> !b[x]
  {
    var raw := new bool[n];
    // ? assert !raw[0];
    b := new bool[n](_ => false);
    // ? assert forall x: nat :: x < n ==> !b[x];
    // ? assert b != raw;
  }

  // R2 · an `exists` over the part already scanned,
  // `invariant hit <==> exists k: nat :: k < i && 7 in shelves[k]`, changes the GOAL LIST. The
  // flag hit sums up the shelves read so far: "some shelf before i holds item 7". At i = 0 the
  // exists is false (no k < 0). One pass adds shelf i, and the verifier finds the new witness
  // k = i by itself (the probe). After the loop the invariant holds at i = |shelves|, so the
  // exists covers every shelf. The binder is typed (k: nat): an untyped k is an int, and k = -1
  // would make shelves[k] undefined.
  method R2_exists(shelves: seq<seq<int>>) returns (hit: bool)
    ensures hit <==> exists k: nat :: k < |shelves| && 7 in shelves[k]
  {
    hit := false;
    for i := 0 to |shelves|
      invariant hit <==> exists k: nat :: k < i && 7 in shelves[k]    // ◀ R2
    {
      // ? assert 7 in shelves[i] ==> exists k: nat :: k < i + 1 && 7 in shelves[k];
      if 7 in shelves[i] { hit := true; }
    }
  }

  // R3 · a slice in an invariant, `invariant has <==> v in s[..j]`, changes the GOAL LIST: the
  // part of s already read is the prefix s[..j], so "v is among the elements read" is
  // `v in s[..j]`. The slice is defined only for j <= |s|; a `for` loop knows 0 <= j <= |s| at
  // its head by itself (a `while` loop needs the bound invariant j <= |s|). The verifier knows by
  // itself that s[..j + 1] is s[..j] plus s[j] for membership, and that s[..|s|] is s (the
  // probes): no assert is needed.
  method R3_slice(s: seq<int>, v: int) returns (has: bool)
    ensures has <==> v in s
  {
    has := false;
    for j := 0 to |s|
      invariant has <==> v in s[..j]      // ◀ R3
    {
      // ? assert v in s[..j + 1] <==> (v in s[..j] || s[j] == v);
      if s[j] == v { has := true; }
    }
    // ? assert s[..|s|] == s;
  }

  // R4 · writing at a computed index, `lamps[s[j]] := true`, changes the CONTEXT: cell s[j] is
  // now true and every other cell keeps its value, so the set of lit lamps grows by exactly s[j]
  // (the probe; old(e) is the value e had when the method was entered). The index s[j] must be
  // below lamps.Length; nothing in the code says so, so the requires must give it for every
  // element of s.
  method R4_write(lamps: array<bool>, s: seq<nat>, j: nat)
    requires j < |s|
    requires forall k: nat :: k < |s| ==> s[k] < lamps.Length     // ◀ R4
    modifies lamps
    ensures lamps[s[j]]
  {
    lamps[s[j]] := true;
    // ? assert forall x: nat :: x < lamps.Length ==> (lamps[x] <==> old(lamps[x]) || x == s[j]);
  }

  // R5 · a nested loop changes the CONTEXT: the inner loop forgets every fact about what it
  // changes (here hit), so the inner invariant must carry the outer one forward. It is the outer
  // invariant with the progress in the current row added:
  //   outer:  hit <==> (shelves before i hold 7)
  //   inner:  hit <==> (shelves before i hold 7) || (the part of shelf i read so far holds 7)
  // At j = 0 the slice is empty and the inner invariant is the outer one; at the end of the row
  // the slice is the whole row, which is the outer invariant at i + 1. The probe is the row part
  // alone: it fails on entry, because hit may already be true from an earlier shelf.
  method R5_nested(shelves: seq<seq<int>>) returns (hit: bool)
    ensures hit <==> exists k: nat :: k < |shelves| && 7 in shelves[k]
  {
    hit := false;
    for i := 0 to |shelves|
      invariant hit <==> exists k: nat :: k < i && 7 in shelves[k]
    {
      for j := 0 to |shelves[i]|
        invariant hit <==> (exists k: nat :: k < i && 7 in shelves[k]) || 7 in shelves[i][..j]   // ◀ R5
        // ? invariant hit <==> 7 in shelves[i][..j]
      {
        if shelves[i][j] == 7 { hit := true; }
      }
    }
  }

  // R6 · a flag for a `forall`, `invariant ok <==> forall c: nat :: c < x ==> s[c] > 0`, changes
  // the GOAL LIST. ok starts true (a forall over nothing is true), and a pass sets it false when
  // the element just read breaks the property. The loop always runs to the end: there is no
  // early exit, so other work in the same method (or a later loop) still happens.
  method R6_flag(s: seq<int>) returns (ok: bool)
    ensures ok <==> forall c: nat :: c < |s| ==> s[c] > 0
  {
    ok := true;
    for x := 0 to |s|
      invariant ok <==> forall c: nat :: c < x ==> s[c] > 0     // ◀ R6
    {
      if s[x] <= 0 { ok := false; }
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R4 + R3 + R2, in one loop with the flag read before the write: was any locker key
  // handed out twice? A fresh scratch array seen records the lockers met so far
  // (seen[x] <==> x in keys[..j], over every locker x: R1, R4, R3). The flag twice is an exists
  // over pairs of positions already read (R2), and it is set from seen's cell BEFORE that cell
  // is written. The probe: from "the cell was already true" the verifier finds an earlier
  // position holding the same key by itself. There is no nested loop and no comparison pass.
  method W1_twice(keys: seq<nat>, n: nat) returns (twice: bool)
    requires forall k: nat :: k < |keys| ==> keys[k] < n
    ensures twice <==> exists p: nat, q: nat :: p < q < |keys| && keys[p] == keys[q]
  {
    var seen := new bool[n](_ => false);
    twice := false;
    for j := 0 to |keys|
      invariant forall x: nat :: x < n ==> (seen[x] <==> x in keys[..j])     // ◀ W1
      invariant twice <==> exists p: nat, q: nat :: p < q < j && keys[p] == keys[q]     // ◀ W1
    {
      // ? assert seen[keys[j]] ==> exists p: nat :: p < j && keys[p] == keys[j];
      if seen[keys[j]] { twice := true; }
      seen[keys[j]] := true;
    }
  }
}
