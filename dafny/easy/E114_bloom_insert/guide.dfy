/* Guide for E114 (Bloom filter insert).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E114_bloom_insert/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny E114` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no filter, no H).
Assumed: Dafny basics (functions and lemmas, `requires`/`ensures`, `assert`, sequences, `%`).
*/
module E114Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // An occupancy map: a seq<bool> with one entry per slot, true when the slot is taken.
  // Slot(i, x) is the i-th slot that item x may use, an int x taken modulo 8 after a shift by 3i.
  // Like any function with a body (not `opaque`), the verifier knows what Slot computes.
  function Slot(i: nat, x: int): nat { (x + 3 * i) % 8 }

  // ==== Part R ===============================================================================

  // R1 · `s[i := v]` (sequence update) is a new sequence: s with position i replaced by v. It
  // changes the GOAL LIST: the index must be in range, 0 <= i < |s|. Afterwards it changes the
  // CONTEXT with no step: same length, v at i, every other position unchanged.
  lemma R1_update(s: seq<bool>, i: nat)
    requires i < |s|                                                  // ◀ R1
  {
    var t := s[i := true];
    // ? assert |t| == |s|;
    // ? assert t[i];
    // ? assert forall j :: 0 <= j < |s| && j != i ==> t[j] == s[j];
    // ? assert s[i] ==> t == s;
    // ? assert t == s;
  }

  // R2 · `x % m` with a literal m > 0 changes the CONTEXT: Dafny's % is Euclidean, so the result
  // lies in 0 .. m - 1 even for a negative x, with no step. A position computed by `% 8` is
  // therefore a valid index into any sequence of length 8. The step is that length.
  lemma R2_mod(s: seq<bool>, x: int)
    requires |s| == 8                                                 // ◀ R2
  {
    var t := s[Slot(1, x) := true];
    // ? assert 0 <= Slot(1, x) < 8;
    // ? assert (-5) % 8 == 3;
    // ? var bad := s[x + 3 := true];
  }

  // R3 · chained updates `s[i := v][j := w]` change the CONTEXT: the updates apply left to
  // right, so position j holds w, and position i still holds v only when i != j (the later write
  // wins). All other positions keep their values.
  lemma R3_chain(s: seq<int>, i: nat, j: nat)
    requires i < |s| && j < |s|
    requires i != j                                                   // ◀ R3
    ensures s[i := 1][j := 2][i] == 1
  {
    // ? assert s[i := 1][j := 2][j] == 2;
    // ? assert s[i := 1][i := 2][i] == 2;
  }

  // R4 · a named result `function F(..): (r: T)` with several `ensures` changes the GOAL LIST:
  // each clause is checked for well-formedness assuming only the clauses above it. A clause that
  // indexes r[j] needs the length of r first. The per-position `<==>` then pins down every
  // element of r: which positions are true, and that no other one is.
  function R4_clear(s: seq<bool>, i: nat): (r: seq<bool>)
    requires i < |s|
    ensures |r| == |s|                                                // ◀ R4
    ensures forall j :: 0 <= j < |s| ==> (r[j] <==> s[j] && j != i)
  {
    s[i := false]
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 + R3 + R4: take the two slots of item x in an 8-slot map. Each slot is one
  // update; the two are chained. Every write is `true`, so even if the two slots were equal no
  // write would undo the other.
  function W1_take(s: seq<bool>, x: int): (r: seq<bool>)
    requires |s| == 8
    ensures |r| == 8
    ensures forall j :: 0 <= j < 8 ==> (r[j] <==> s[j] || j == Slot(0, x) || j == Slot(1, x))
  {
    s[Slot(0, x) := true]
     [Slot(1, x) := true]                                             // ◀ W1
  }
}
