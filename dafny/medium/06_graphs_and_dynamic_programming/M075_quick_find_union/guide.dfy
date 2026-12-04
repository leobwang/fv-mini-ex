/* Guide for M075 (Quick-find union).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet). A probe that is not
    an `assert` is a broken alternative: uncomment it to see what goes wrong.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/06_graphs_and_dynamic_programming/M075_quick_find_union/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M075` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no labels merged, no union).
Assumed: Dafny basics (methods, `requires`/`ensures`, `modifies`, `for` loops with invariants,
arrays, sequences).
*/
module M075Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Plain integer arrays `a: array<int>`, changed in place. Every method below `modifies a`, and
  // its ensures compare the final contents with the contents at the start, `old(…)`.

  // ==== Part R ===============================================================================

  // R1 · `old(e)` changes the GOAL it appears in: it is e evaluated in the state where the METHOD
  // started, in an ensures, an invariant or an assert alike. Inside a loop it is still the
  // method's start, not the loop's. `old(a[..])` is the whole starting contents as a sequence,
  // and old(…) around a comparison is the comparison of the old values.
  method R1_old(a: array<int>)
    requires a.Length > 0
    modifies a
    ensures a[0] == old(a[0]) + 3
  {
    a[0] := a[0] + 1;
    for i := 0 to 2
      invariant a[0] == old(a[0]) + 1 + i     // ◀ R1
      // ? invariant a[0] == old(a[0]) + i
    {
      a[0] := a[0] + 1;
    }
    // ? assert old(a[..])[0] == old(a[0]);
    // ? assert old(a[0] == 5) == (old(a[0]) == 5);
  }

  // R2 · a snapshot `var v := a[j];` changes the CONTEXT: v == a[j] at that point, and v is a
  // local, so later writes to the array do not touch it. After a[j] is overwritten, v still holds
  // the old value (v == old(a[j]) when nothing was written before), but a[j] does not.
  method R2_snapshot(a: array<int>, j: nat) returns (r: int)
    requires j < a.Length
    modifies a
    ensures a[j] == 0 && r == old(a[j])
  {
    var v := a[j];
    a[j] := 0;
    // ? assert v == old(a[j]);
    // ? assert a[j] == old(a[j]);
    r := v;
    // ? r := a[j];
  }

  // R3 · an in-place loop: a loop that writes the array `a` forgets, at its head, every cell of
  // `a` (ANNOTATION_EFFECTS: "a loop that writes an array"). Two invariants give them back, and
  // change the CONTEXT at the loop head:
  //   the DONE part:      every cell k < i holds its new value, written in terms of old(a[k]);
  //   the UNTOUCHED part: every cell k >= i still holds old(a[k]).
  // The untouched part is what the body reads at a[i]. A body that writes only on some passes
  // (an `if` with no `else`) is fine: on the other passes a[i] == old(a[i]) is the new value.
  method R3_inplace(a: array<int>)
    modifies a
    ensures forall k :: 0 <= k < a.Length ==> a[k] == (if old(a[k]) < 0 then 0 else old(a[k]))
  {
    for i := 0 to a.Length
      invariant forall k :: 0 <= k < i ==> a[k] == (if old(a[k]) < 0 then 0 else old(a[k]))   // ◀ R3
      invariant forall k :: i <= k < a.Length ==> a[k] == old(a[k])                          // ◀ R3
    {
      // ? assert a[i] == old(a[i]);
      if a[i] < 0 { a[i] := 0; }
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R2 + R3: shift every entry so that position j becomes 0 (subtract the old a[j] from
  // all). Position j itself changes during the loop, so the amount is read ONCE, before the loop
  // (R2). Reading it again inside the loop gives 0 on every pass after j.
  method W1_shift_to_zero(a: array<int>, j: nat)
    requires j < a.Length
    modifies a
    ensures forall k :: 0 <= k < a.Length ==> a[k] == old(a[k]) - old(a[j])
  {
    var v := a[j];
    for i := 0 to a.Length
      invariant forall k :: 0 <= k < i ==> a[k] == old(a[k]) - v      // ◀ W1
      invariant forall k :: i <= k < a.Length ==> a[k] == old(a[k])   // ◀ W1
    {
      // ? assert a[j] == v;
      // ? v := a[j];
      a[i] := a[i] - v;
    }
  }

  // W2 · R1 + R3: a pairwise postcondition from a pointwise invariant. Adding d to every entry
  // keeps which entries are equal: a[x] == a[y] exactly when old(a[x]) == old(a[y]). The loop
  // only needs the pointwise facts (R3); at i = a.Length the done part gives every pair with no
  // further step.
  method W2_add_everywhere(a: array<int>, d: int)
    modifies a
    ensures forall x, y :: 0 <= x < a.Length && 0 <= y < a.Length ==> (a[x] == a[y] <==> old(a[x]) == old(a[y]))
  {
    for i := 0 to a.Length
      invariant forall k :: 0 <= k < i ==> a[k] == old(a[k]) + d       // ◀ W2
      invariant forall k :: i <= k < a.Length ==> a[k] == old(a[k])
    {
      a[i] := a[i] + d;
    }
    // ? assert forall k :: 0 <= k < a.Length ==> a[k] == old(a[k]) + d;
  }
}
