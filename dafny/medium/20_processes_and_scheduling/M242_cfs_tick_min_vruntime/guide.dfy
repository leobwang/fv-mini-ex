/* Guide for M242 (CFS tick and monotone min_vruntime).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/20_processes_and_scheduling/M242_cfs_tick_min_vruntime/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny M242` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (arcade scores, not vruntimes).
Assumed: Dafny basics (methods, `requires`/`ensures`, `for` loops with invariants, arrays,
sequences and slices, ghost functions), and from M236: `modifies a`, `old(a[k])` in specs and
invariants, and the two invariants of a loop that rewrites an array in place.
*/
module M242Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // An arcade machine keeps its players' scores in an array; a player's number is the index.
  // Larger(p, q) is the larger of two ints. It is compiled, so code may call it.
  // Best(s) is the highest score in a nonempty sequence. Like most recursive spec functions on
  // sequences it peels off the LAST element: Best(s) is defined from Best(s[..|s| - 1]). It is
  // ghost: specs, invariants and asserts may use it, code may not.
  function Larger(p: int, q: int): int { if p >= q then p else q }

  ghost function Best(s: seq<int>): int
    requires |s| > 0
  {
    if |s| == 1 then s[0] else Larger(Best(s[..|s| - 1]), s[|s| - 1])
  }

  // ==== Part R ===============================================================================

  // R1 · a running index k with a tie-break changes the GOAL LIST: three invariants. k is read as
  // a[k], so it needs a bound (0 <= k < i), or every a[k] is "index out of range". "k is a best
  // so far" (a[j] <= a[k] for every visited j) is the main one. When two players tie, the test
  // decides which index is kept: `>=` moves k to the later one, so here k is the LAST best, and
  // the third invariant says so: every visited index after k is strictly lower. The probe in the
  // body asks whether ties can happen at all.
  method R1_last_best(a: array<int>) returns (k: int)
    requires a.Length > 0
    ensures 0 <= k < a.Length
    ensures forall j :: 0 <= j < a.Length ==> a[j] <= a[k]
    ensures forall j :: k < j < a.Length ==> a[j] < a[k]
  {
    k := 0;
    for i := 1 to a.Length
      invariant 0 <= k < i                                  // ◀ R1
      invariant forall j :: 0 <= j < i ==> a[j] <= a[k]     // ◀ R1
      invariant forall j :: k < j < i ==> a[j] < a[k]       // ◀ R1
    {
      // ? assert a[i] < a[k] || a[k] < a[i];
      if a[i] >= a[k] {
        k := i;
      }
    }
  }

  // R2 · one write `a[k] := a[k] + d` changes the CONTEXT. Afterwards the whole array, as a
  // sequence, is the old one with entry k replaced: a[..] == old(a[..])[k := old(a[k]) + d],
  // with no step. What was known about the cells before the write is now known about old(a[j]),
  // and only for the other cells about a[j]: here k was a best before the write, and nothing says
  // it still is (d may be negative).
  method R2_write(a: array<int>, k: int, d: int)
    requires 0 <= k < a.Length
    requires forall j :: 0 <= j < a.Length ==> a[j] <= a[k]
    modifies a
    ensures a[..] == old(a[..])[k := old(a[k]) + d]
  {
    a[k] := a[k] + d;                                       // ◀ R2
    // ? assert forall j :: 0 <= j < a.Length && j != k ==> a[j] == old(a[j]);
    // ? assert forall j :: 0 <= j < a.Length ==> old(a[j]) <= old(a[k]);
    // ? assert forall j :: 0 <= j < a.Length ==> a[j] <= a[k];
  }

  // R3 · `assert s[..i + 1][..i] == s[..i];` changes the CONTEXT. To unfold Best(s[..i + 1]) one
  // element, the verifier needs "s[..i + 1] without its last element is s[..i]", which it does
  // not see by itself. The assert makes it compare the two sequences element by element
  // (extensionality); afterwards Best(s[..i + 1]) unfolds to Larger(Best(s[..i]), s[i]). The
  // one-element case Best(s[..1]) == s[0] needs no step.
  lemma R3_unfold(s: seq<int>, i: int)
    requires 1 <= i < |s|
    ensures Best(s[..i + 1]) == Larger(Best(s[..i]), s[i])
  {
    // ? assert Best(s[..1]) == s[0];
    assert s[..i + 1][..i] == s[..i];                       // ◀ R3
  }

  // R4 · a running value tied to a recursive ghost function, `invariant b == Best(a[..i])`,
  // changes the GOAL LIST. Code cannot call Best, so a compiled variable b follows it: it starts
  // at a[0] (the R3 one-element case) and the loop runs from 1. In the body the R3 step unfolds
  // Best(a[..i + 1]). After the loop the invariant holds at i = a.Length, and a[..a.Length] is
  // different text from a[..] until one more extensionality step.
  method R4_best(a: array<int>) returns (b: int)
    requires a.Length > 0
    ensures b == Best(a[..])
  {
    b := a[0];
    for i := 1 to a.Length
      invariant b == Best(a[..i])                           // ◀ R4
    {
      assert a[..i + 1][..i] == a[..i];                     // ◀ R4
      b := Larger(b, a[i]);
    }
    // ? assert b == Best(a[..a.Length]);
    // ? assert b == Best(a[..]);
    assert a[..a.Length] == a[..];                          // ◀ R4
  }

  // R5 · an ordering fact about a recursive function changes the GOAL LIST when the loop must
  // carry it. "Best(s) is at least every element of s" is true, but it takes an induction, so
  // the verifier does not know it: the probe in the lemma is unknown. A loop that already follows
  // Best with b can carry the fact itself, as a second invariant about the visited cells, and
  // needs no lemma.
  lemma R5_unknown(s: seq<int>)
    requires |s| > 0
  {
    // ? assert s[0] <= Best(s);
  }

  method R5_bound(a: array<int>) returns (b: int)
    requires a.Length > 0
    ensures b == Best(a[..])
    ensures forall j :: 0 <= j < a.Length ==> a[j] <= b
  {
    b := a[0];
    for i := 1 to a.Length
      invariant b == Best(a[..i])
      invariant forall j :: 0 <= j < i ==> a[j] <= b        // ◀ R5
    {
      assert a[..i + 1][..i] == a[..i];
      b := Larger(b, a[i]);
    }
    assert a[..a.Length] == a[..];
  }

  // ==== Part W ===============================================================================

  // W1 · R2 + R4 + R5 in ONE pass that writes as it goes: a bonus round adds d to every score in
  // place, and the same loop keeps the new best b. The state b is carried from slot to slot
  // while the slots change under it, so the loop needs M236's two in-place invariants (visited
  // cells are old + d, unvisited cells untouched) besides R4's and R5's. The unfold step comes
  // AFTER the write of cell i: it is about the array as it is then. Slot 0 is done before the
  // loop, so b can start at the new a[0].
  method W1_bonus(a: array<int>, d: int) returns (b: int)
    requires a.Length > 0
    modifies a
    ensures forall j :: 0 <= j < a.Length ==> a[j] == old(a[j]) + d
    ensures b == Best(a[..])
    ensures forall j :: 0 <= j < a.Length ==> a[j] <= b
  {
    a[0] := a[0] + d;
    b := a[0];
    for i := 1 to a.Length
      invariant forall j :: 0 <= j < i ==> a[j] == old(a[j]) + d
      invariant forall j :: i <= j < a.Length ==> a[j] == old(a[j])   // ◀ W1
      invariant b == Best(a[..i])                                     // ◀ W1
      invariant forall j :: 0 <= j < i ==> a[j] <= b                  // ◀ W1
    {
      a[i] := a[i] + d;
      assert a[..i + 1][..i] == a[..i];                               // ◀ W1
      b := Larger(b, a[i]);
    }
    assert a[..a.Length] == a[..];
  }
}
