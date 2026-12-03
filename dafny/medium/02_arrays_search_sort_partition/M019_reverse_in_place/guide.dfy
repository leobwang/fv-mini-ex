/* Guide for M019 (Reverse in place).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/02_arrays_search_sort_partition/M019_reverse_in_place/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M019` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no reversal, no mirrored values).
Assumed: Dafny basics (methods, `requires`/`ensures`, `modifies`, loops with invariants, arrays,
quantifiers).
*/
module M019Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Arrays changed in place: doubling every element, swapping two arrays element by element,
  // zeroing both ends of an array. A method that writes an array `a` declares `modifies a`, and
  // `old(a[k])` names the value a[k] had when the method started.

  // ==== Part R ===============================================================================

  // R1 · the simultaneous assignment `a[i], a[j] := a[j], a[i];` changes the CONTEXT. Both
  // right-hand sides are read BEFORE either element is written, so afterwards a[i] holds the old
  // a[j] and a[j] the old a[i]; every other element keeps its value. No temporary is needed.
  // (When i == j both sides write the same value, which Dafny allows.)
  method R1_swap(a: array<int>, i: nat, j: nat)
    requires i < a.Length && j < a.Length
    modifies a
    ensures a[i] == old(a[j])
    ensures a[j] == old(a[i])
  {
    a[i], a[j] := a[j], a[i];        // ◀ R1
    // ? assert forall k :: 0 <= k < a.Length && k != i && k != j ==> a[k] == old(a[k]);
  }

  // R2 · `old(a[k])` inside a loop invariant changes the GOAL LIST: the invariant relates the
  // array now to the array at the start of the method. A loop that writes `a` forgets everything
  // about `a`, so it needs TWO zone invariants:
  //   the done zone      forall k :: 0 <= k < i ==> a[k] == F(old(a[k]))
  //   the untouched zone forall k :: i <= k < a.Length ==> a[k] == old(a[k])
  // The untouched zone is what tells the body that a[i] still holds its old value.
  method R2_double(a: array<int>)
    modifies a
    ensures forall k :: 0 <= k < a.Length ==> a[k] == 2 * old(a[k])
  {
    for i := 0 to a.Length
      invariant forall k :: 0 <= k < i ==> a[k] == 2 * old(a[k])            // ◀ R2
      invariant forall k :: i <= k < a.Length ==> a[k] == old(a[k])         // ◀ R2
    {
      // ? assert a[i] == old(a[i]);
      // ? assert a[i] == 2 * old(a[i]);
      a[i] := 2 * a[i];
    }
  }

  // R3 · two indices that meet in the middle: i from the left and its mirror n - 1 - i from the
  // right, with `while i < n / 2` and `invariant 0 <= i <= n / 2`. That bound changes the CONTEXT
  // AFTER the loop: with the negated guard it gives i == n / 2. It also keeps an index such as
  // n - 1 - k in range inside an invariant that quantifies over k < i. It is NOT what puts the
  // body's indices in range: the guard i < n / 2 gives i < n - 1 - i < n, and Dafny infers
  // 0 <= i by itself for a counter that starts at 0 and only grows.
  method R3_mirror(a: array<int>) returns (c: nat)
    ensures c <= a.Length / 2
  {
    var n := a.Length;
    var i := 0;
    c := 0;
    while i < n / 2
      invariant 0 <= i <= n / 2                 // ◀ R3
      invariant c <= i
    {
      // ? assert i < n - 1 - i < n;
      if a[i] == a[n - 1 - i] { c := c + 1; }
      i := i + 1;
    }
    // ? assert i == n / 2;
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2: swap two arrays element by element. Each pass swaps a[i] with b[i] (R1, across
  // two different arrays). Done zone: the first i positions are swapped; untouched zone: the rest
  // still hold their old values (R2), for both arrays.
  method W1_swap_arrays(a: array<int>, b: array<int>)
    requires a != b && a.Length == b.Length
    modifies a, b
    ensures forall k :: 0 <= k < a.Length ==> a[k] == old(b[k]) && b[k] == old(a[k])
  {
    for i := 0 to a.Length
      invariant forall k :: 0 <= k < i ==> a[k] == old(b[k]) && b[k] == old(a[k])            // ◀ W1
      invariant forall k :: i <= k < a.Length ==> a[k] == old(a[k]) && b[k] == old(b[k])     // ◀ W1
    {
      a[i], b[i] := b[i], a[i];
    }
  }

  // W2 · R2 + R3: set both ends of the array to 0, moving inward, and leave the middle element
  // (odd length) alone. THREE zones: the left part [0, i) and the right part [n - i, n) are done;
  // the middle [i, n - i) is untouched. After the loop i == n / 2 (R3), so the middle is the one
  // element a[n / 2] when n is odd and empty when n is even.
  method W2_zero_ends(a: array<int>)
    modifies a
    ensures forall k :: 0 <= k < a.Length / 2 ==> a[k] == 0
    ensures forall k :: a.Length - a.Length / 2 <= k < a.Length ==> a[k] == 0
    ensures a.Length % 2 == 1 ==> a[a.Length / 2] == old(a[a.Length / 2])
  {
    var n := a.Length;
    var i := 0;
    while i < n / 2
      invariant 0 <= i <= n / 2                                       // ◀ W2
      invariant forall k :: 0 <= k < i ==> a[k] == 0                  // ◀ W2
      invariant forall k :: n - i <= k < n ==> a[k] == 0              // ◀ W2
      invariant forall k :: i <= k < n - i ==> a[k] == old(a[k])      // ◀ W2
    {
      // ? assert n - 1 - i == n - (i + 1);
      a[i], a[n - 1 - i] := 0, 0;
      i := i + 1;
    }
  }
}
