/* Guide for E014 (Swap).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E014_swap/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny E014` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no swaps, no reversal).
Assumed: Dafny basics (methods, `requires`/`ensures`/`modifies`, `old`, `for` loops with
invariants, arrays and the slice `b[..]`).
*/
module E014Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Bump(b, k) adds 1 to b[k]. Its second `ensures` (the "frame") says every other element keeps
  // its value. Callers know only these `ensures`, never the body.
  method Bump(b: array<int>, k: int)
    requires 0 <= k < b.Length
    modifies b
    ensures b[k] == old(b[k]) + 1
    ensures forall m :: 0 <= m < b.Length && m != k ==> b[m] == old(b[m])   // ◀ R3
  {
    b[k] := b[k] + 1;
  }

  // Rotate3(b) moves the three elements of b one place left: (x, y, z) becomes (y, z, x). Its
  // second `ensures` says, in addition, that b is a permutation of its old contents.
  method Rotate3(b: array<int>)
    requires b.Length == 3
    modifies b
    ensures b[..] == [old(b[1]), old(b[2]), old(b[0])]
    ensures multiset(b[..]) == multiset(old(b[..]))   // ◀ W1
  {
    b[0], b[1], b[2] := b[1], b[2], b[0];
  }

  // ==== Part R ===============================================================================

  // R1 · `p, q, r := e1, e2, e3;` (parallel assignment) changes the CONTEXT: all right-hand sides
  // are evaluated first, in the state BEFORE the statement; then all left-hand sides are written.
  // So `r := p` inside it reads the old p, not the new one. Array elements may be left-hand sides
  // too (`b[0], b[1] := …`).
  method R1_rotate(x: int, y: int, z: int) returns (p: int, q: int, r: int)
    ensures p == y && q == z && r == x
  {
    p, q, r := x, y, z;
    // ? assert p == x;
    p, q, r := q, r, p;          // ◀ R1
    // ? assert r == x;
  }

  // R2 · `multiset(s)` is the bag of the elements of s: order forgotten, repetitions counted.
  // `multiset(s)[v]` is how often v occurs in s. `multiset(b[..]) == multiset(old(b[..]))` says
  // "b holds the same elements as at the start, possibly reordered" (a permutation). After writes
  // that only move elements around, the verifier proves it by itself; across a loop it is forgotten
  // unless an invariant keeps it.
  method R2_multiset(b: array<int>, n: nat)
    requires b.Length >= 3
    modifies b
    ensures multiset(b[..]) == multiset(old(b[..]))
  {
    // ? assert multiset([4, 4, 7])[4] == 2;
    // ? assert multiset([4, 7]) == multiset([7, 4]);
    // ? assert [4, 7] == [7, 4];
    for k := 0 to n
      invariant multiset(b[..]) == multiset(old(b[..]))   // ◀ R2
    {
      b[0], b[1], b[2] := b[1], b[2], b[0];
      // ? assert b[..] == old(b[..]);
    }
    // ? b[0] := b[1];
  }

  // R3 · a method call as a statement, `Bump(b, 1);`, changes the CONTEXT: the callee's `requires`
  // at these arguments becomes a goal here, and afterwards its `ensures` at these arguments are
  // known, with `old` meaning "just before the call". Nothing else about the callee is known: a
  // fact its body happens to keep (here: the other elements) is lost unless an `ensures` says it.
  method R3_call(b: array<int>)
    requires b.Length == 3
    modifies b
    ensures b[..] == [old(b[0]), old(b[1]) + 1, old(b[2])]
  {
    // ? Bump(b, 3);
    Bump(b, 1);                  // ◀ R3
    // ? assert b[1] == old(b[1]) + 1;
    // ? assert b[0] == old(b[0]);
  }

  // ==== Part W ===============================================================================

  // W1 · R3 + R2: a caller that promises "b is a permutation of its old contents" and gets it from
  // a call. The verifier does NOT derive the caller's multiset fact from Rotate3's first `ensures`
  // (the sequence of the three old values) by itself: it takes Rotate3's own multiset `ensures`.
  method W1_permute(b: array<int>)
    requires b.Length == 3
    modifies b
    ensures multiset(b[..]) == multiset(old(b[..]))
  {
    Rotate3(b);
    // ? assert b[..] == [old(b[1]), old(b[2]), old(b[0])];
    // ? assert multiset(b[..]) == multiset([old(b[1]), old(b[2]), old(b[0])]);
    // ? assert old(b[..]) == [old(b[0]), old(b[1]), old(b[2])];
  }
}
