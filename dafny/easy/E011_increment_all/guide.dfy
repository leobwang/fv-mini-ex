/* Guide for E011 (Increment all).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E011_increment_all/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny E011` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no incrementing).
Assumed: Dafny basics (methods, `requires`/`ensures`, `while` and `for` loops with invariants,
arrays `a[i]` and `a.Length`).
*/
module E011Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // None: every entry is a method on an `array<int>` that it changes in place. A counter in
  // a[0] (R2), a prefix set to 0 (R3), and a shift by one place (W1).

  // ==== Part R ===============================================================================

  // R1 · `modifies a` changes the GOAL LIST: the method may write the elements of a, and every
  // other array that existed when it started must keep its elements. Writing an array that is not
  // listed is an error. Callers then know that only a may have changed.
  method R1_modifies(a: array<int>, b: array<int>)
    requires a.Length > 0 && b.Length > 0
    modifies a
  {
    a[0] := 5;
    // ? b[0] := 5;
  }

  // The caller's side: after the call only a may have changed, so b (another array) is unchanged.
  method R1_caller(a: array<int>, b: array<int>)
    requires a.Length > 0 && b.Length > 0
    requires a != b
    modifies a
  {
    R1_modifies(a, b);
    // ? assert b[0] == old(b[0]);
  }

  // R2 · `old(e)` is the value e had when the method started. In a loop invariant it relates the
  // array now to the array at the start, which the `ensures` talks about. It changes the GOAL LIST:
  // the invariant `a[0] == old(a[0]) + i` is proved at i = 0 (nothing changed yet) and kept by one
  // pass, and at i = n it is the `ensures`.
  method R2_old(a: array<int>, n: nat)
    requires a.Length > 0
    modifies a
    ensures a[0] == old(a[0]) + n
  {
    // ? assert a[0] == old(a[0]);
    for i := 0 to n
      invariant a[0] == old(a[0]) + i     // ◀ R2
    {
      a[0] := a[0] + 1;
      // ? assert a[0] == old(a[0]) + i + 1;
    }
  }

  // R3 · a frame invariant `forall k :: lo <= k < hi ==> a[k] == old(a[k])` changes the GOAL LIST.
  // A loop that writes a forgets EVERYTHING about a's elements, even the ones it never writes:
  // the verifier knows only what the invariants say. So the part the loop leaves alone needs its
  // own invariant saying it still holds its old values.
  method R3_frame(a: array<int>, m: nat)
    requires m <= a.Length
    modifies a
    ensures forall k :: 0 <= k < m ==> a[k] == 0
    ensures forall k :: m <= k < a.Length ==> a[k] == old(a[k])
  {
    for i := 0 to m
      invariant forall k :: 0 <= k < i ==> a[k] == 0
      invariant forall k :: m <= k < a.Length ==> a[k] == old(a[k])   // ◀ R3
    {
      // ? assert a[i] == old(a[i]);
      a[i] := 0;
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R2 + R3: shift every element one place to the left (the last element stays). The loop
  // body READS a[i + 1], which the loop has not written yet. Two zones:
  //   done:      the first i positions hold the old value of their right neighbour (R2);
  //   untouched: positions i and beyond still hold their old values (R3), so a[i + 1] is old.
  // This time the untouched zone shrinks as i grows.
  method W1_shift_left(a: array<int>)
    requires a.Length > 0
    modifies a
    ensures forall k :: 0 <= k < a.Length - 1 ==> a[k] == old(a[k + 1])
  {
    for i := 0 to a.Length - 1
      invariant forall k :: 0 <= k < i ==> a[k] == old(a[k + 1])       // ◀ W1
      invariant forall k :: i <= k < a.Length ==> a[k] == old(a[k])    // ◀ W1
    {
      // ? assert a[i + 1] == old(a[i + 1]);
      a[i] := a[i + 1];
    }
  }
}
