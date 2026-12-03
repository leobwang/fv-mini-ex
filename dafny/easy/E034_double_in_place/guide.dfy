/* Guide for E034 (Double in place).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E034_double_in_place/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny E034` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no doubling, no shifting).
Assumed: Dafny basics (methods, `requires`/`ensures`, arrays, `modifies`, `old`).
*/
module E034Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // None besides the methods each entry declares. Each one changes an `array<int>` in place.

  // ==== Part R ===============================================================================

  // R1 · the aggregate forall statement `forall i | R(i) { a[i] := e; }` changes the CONTEXT: it
  // performs every update a[i] := e for all i with R(i) at once, and afterwards the verifier knows
  // a[i] == e for each such i. It needs `modifies a`, no loop and no invariant. The range R(i)
  // must keep every index it writes or reads in bounds.
  method R1_fill_index(a: array<int>)
    modifies a
    ensures forall k :: 0 <= k < a.Length ==> a[k] == k
  {
    // ? assert a.Length > 0 ==> a[0] == 0;
    // ? forall i | 0 <= i <= a.Length { a[i] := 0; }
    forall i | 0 <= i < a.Length { a[i] := i; }          // ◀ R1
    // ? assert a.Length > 2 ==> a[2] == 2;
  }

  // R2 · inside a forall statement every right-hand side reads the array as it was BEFORE the
  // statement: all reads happen, then all writes. So `a[i] := a[j]` takes the old a[j] even when
  // another index writes a[j]; nothing is overwritten before it is read. Here: reverse in place.
  // Toggling the step only shows that the statement is needed (as for R1); the two probes are the
  // R2 experiment: the last element holds the old a[0], read before any write.
  method R2_reverse(a: array<int>)
    modifies a
    ensures forall k :: 0 <= k < a.Length ==> a[k] == old(a[a.Length - 1 - k])
  {
    forall i | 0 <= i < a.Length { a[i] := a[a.Length - 1 - i]; }   // ◀ R2
    // ? assert a.Length > 1 ==> a[a.Length - 1] == old(a[0]);
    // ? assert a.Length > 1 ==> a[a.Length - 1] == old(a[a.Length - 1]);
  }

  // R3 · the range of a forall statement chooses WHICH indices are written; every element outside
  // the range keeps its old value, and the verifier knows that by itself. Here: zero the elements
  // at even indices and leave the odd ones alone.
  method R3_zero_evens(a: array<int>)
    modifies a
    ensures forall k :: 0 <= k < a.Length && k % 2 == 0 ==> a[k] == 0
    ensures forall k :: 0 <= k < a.Length && k % 2 == 1 ==> a[k] == old(a[k])
  {
    forall i | 0 <= i < a.Length
      && i % 2 == 0                                      // ◀ R3
    { a[i] := 0; }
    // ? assert a.Length > 1 ==> a[1] == old(a[1]);
  }

  // ==== Part W ===============================================================================

  // W1 · R2 + R3: swap neighbours (a[0] with a[1], a[2] with a[3], …) in an array of even length,
  // with one forall statement. Each index reads its partner's OLD value (R2); the right-hand side
  // reads a[i + 1] at even i, which is in bounds only because the length is even (the range, R3,
  // and the requires together keep every read inside the array).
  method W1_swap_pairs(a: array<int>)
    requires a.Length % 2 == 0                           // ◀ W1
    modifies a
    ensures forall k :: 0 <= k < a.Length / 2 ==> a[2 * k] == old(a[2 * k + 1])
    ensures forall k :: 0 <= k < a.Length / 2 ==> a[2 * k + 1] == old(a[2 * k])
  {
    forall i | 0 <= i < a.Length { a[i] := if i % 2 == 0 then a[i + 1] else a[i - 1]; }
    // ? assert a.Length > 1 ==> a[1] == old(a[0]);
  }
}
