/* Guide for M082 (Word frequency).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/07_strings_parsing_encodings/M082_word_frequency/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M082` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no words, no counts in a map).
Assumed: Dafny basics (methods, `requires`/`ensures`, `for` loops with invariants, sequences and
slices, maps `map<K, V>` with `k in m`, `m[k]`, `m[k := v]` as in E015).
*/
module M082Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Occ(s, x) = how many times the number x occurs in s. Like most recursive spec functions on
  // sequences, it peels off the LAST element: Occ(s, x) is defined from Occ(s[..|s| - 1], x).
  function Occ(s: seq<int>, x: int): nat {
    if |s| == 0 then 0 else Occ(s[..|s| - 1], x) + (if s[|s| - 1] == x then 1 else 0)
  }

  // ==== Part R ===============================================================================

  // R1 · `r := m[k := v]` changes the CONTEXT: afterwards k in r and r[k] == v, and every other key
  // keeps its membership and its value. Reading `m[k]` is allowed only where `k in m` is known
  // (otherwise: "element might not be in domain"), so `m[k := m[k] + 1]` belongs in a branch
  // `if k in m`.
  method R1_update(m: map<int, int>, k: int) returns (r: map<int, int>)
    ensures k in r && r[k] == 5
    ensures forall j :: j != k ==> (j in r <==> j in m)
    ensures forall j :: j in m && j != k ==> r[j] == m[j]
  {
    // ? var bad := m[k];
    r := m;
    r := m[k := 5];                       // ◀ R1
    // ? assert r.Keys == m.Keys + {k};
    // ? assert forall j :: j in r ==> j in m;
  }

  // R2 · `invariant forall x :: x in t <==> x in s[..i]` changes the GOAL LIST: it tracks a map's
  // KEY SET through the loop. Adding s[i] as a key turns "the elements of s[..i]" into "the elements
  // of s[..i + 1]"; the verifier sees that by itself (membership in a slice is by index). After the
  // loop, at i = |s|, it is the key-set postcondition.
  method R2_keys(s: seq<int>) returns (t: map<int, bool>)
    ensures forall x :: x in t <==> x in s
  {
    t := map[];
    for i := 0 to |s|
      invariant forall x :: x in t <==> x in s[..i]     // ◀ R2
    {
      // ? assert forall x :: x in s[..i + 1] <==> x in s[..i] || x == s[i];
      t := t[s[i] := true];
    }
  }

  // R3 · `assert s[..k + 1][..k] == s[..k];` changes the CONTEXT. To unfold Occ(s[..k + 1], x) one
  // element, the verifier needs "s[..k + 1] without its last element is s[..k]". It does not see
  // that by itself: the assert makes it compare the two sequences element by element
  // (extensionality), and afterwards Occ(s[..k + 1], x) unfolds for EVERY x at once.
  lemma R3_unfold(s: seq<int>, k: nat)
    requires k < |s|
    ensures forall x :: Occ(s[..k + 1], x) == Occ(s[..k], x) + (if s[k] == x then 1 else 0)
  {
    assert s[..k + 1][..k] == s[..k];     // ◀ R3
  }

  // R4 · a companion invariant for the ZERO case changes the GOAL LIST. "x is not in s, so
  // Occ(s, x) == 0" is true, but the verifier knows it only by induction on s, which it does not do
  // inside a method. Instead of a lemma, carry it through the loop as an invariant: at i = 0 it is
  // trivial, and one pass keeps it (R3 unfolds Occ one element, and s[i] is not x).
  method R4_absent(s: seq<int>, x: int)
    ensures x !in s ==> Occ(s, x) == 0
  {
    for i := 0 to |s|
      invariant x !in s[..i] ==> Occ(s[..i], x) == 0   // ◀ R4
    {
      assert s[..i + 1][..i] == s[..i];
    }
    // ? assert x !in s[..|s|] ==> Occ(s[..|s|], x) == 0;
    // ? assert x !in s ==> Occ(s, x) == 0;
    assert s[..|s|] == s;                 // ◀ R4
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2: map each number of s to the index of its FIRST occurrence.
  //   invariant 1: the keys are exactly the numbers seen so far (R2);
  //   invariant 2: every stored index is right (the postcondition with |s| replaced by i);
  //   body: insert only when s[i] is new (R1); an old key keeps its value.
  method W1_first_index(s: seq<int>) returns (f: map<int, nat>)
    ensures forall x :: x in f <==> x in s
    ensures forall x :: x in f ==> f[x] < |s| && s[f[x]] == x && x !in s[..f[x]]
  {
    f := map[];
    for i := 0 to |s|
      invariant forall x :: x in f <==> x in s[..i]                                     // ◀ W1
      invariant forall x :: x in f ==> f[x] < i && s[f[x]] == x && x !in s[..f[x]]       // ◀ W1
    {
      if s[i] !in f {
        // ? assert s[i] !in s[..i];
        f := f[s[i] := i];
      }
    }
  }
}
