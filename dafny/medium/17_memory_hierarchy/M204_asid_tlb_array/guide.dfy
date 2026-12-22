/* Guide for M204 (ASID-tagged TLB).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/17_memory_hierarchy/M204_asid_tlb_array/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M204` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (hotel key cards).
Assumed: Dafny basics (methods, `requires`/`ensures`, `for` loops with invariants, arrays,
datatypes with update syntax `d.(f := v)`, maps, ghost predicates).
*/
module M204Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A hotel issues key cards. Card(active, room, guest): an active card opens room `room` and was
  // issued to `guest`. Opens(c, r) is a compiled predicate, so code may call it. OneKey(a): no two
  // active cards open the same room. Agree(a, booked): every active card belongs to the guest the
  // ghost map booked (room to guest) has in its room.
  datatype Card = Card(active: bool, room: int, guest: int)

  predicate Opens(c: Card, r: int)
  {
    c.active && c.room == r
  }

  ghost predicate OneKey(a: array<Card>)
    reads a
  {
    forall p, q :: 0 <= p < a.Length && 0 <= q < a.Length && p != q && a[p].active ==> !Opens(a[q], a[p].room)
  }

  ghost predicate Agree(a: array<Card>, booked: map<int, int>)
    reads a
  {
    forall k :: 0 <= k < a.Length && a[k].active ==> a[k].room in booked && booked[a[k].room] == a[k].guest
  }

  // ==== Part R ===============================================================================

  // R1 · a scan: `for i := 0 to a.Length` with the invariant "none of the cells scanned so far
  // matches" changes the GOAL LIST. A `return` inside the loop ends that path: the `ensures` are
  // goals there, and the invariant is not checked. After the loop the invariant holds at
  // i = a.Length: no cell matches at all.
  method R1_find(a: array<Card>, r: int) returns (found: bool, g: int)
    ensures !found ==> forall k :: 0 <= k < a.Length ==> !Opens(a[k], r)
  {
    for i := 0 to a.Length
      invariant forall k :: 0 <= k < i ==> !Opens(a[k], r)   // ◀ R1
    {
      if Opens(a[i], r) {
        // ? assert a[i].active;
        return true, a[i].guest;
      }
    }
    // ? assert forall k :: 0 <= k < a.Length ==> !Opens(a[k], r);
    return false, 0;
  }

  // R2 · `break` changes the CONTEXT after the loop: there, either the loop ran to the end (the
  // invariant at i = a.Length) or it left at the break (the state there, j == i with a match). The
  // invariant is not checked at a break, so "none so far" survives finding a match. A variable
  // assigned only just before the break keeps its old value on the other exit: no invariant is
  // needed for j.
  method R2_first(a: array<Card>, r: int, d: int) returns (j: int)
    requires 0 <= d < a.Length
    ensures 0 <= j < a.Length
    ensures Opens(a[j], r) || forall k :: 0 <= k < a.Length ==> !Opens(a[k], r)
  {
    j := d;
    for i := 0 to a.Length
      invariant forall k :: 0 <= k < i ==> !Opens(a[k], r)
    {
      if Opens(a[i], r) {
        j := i;
        break;                                                  // ◀ R2
      }
    }
    // ? assert j == d;
    // ? assert j == d || Opens(a[j], r);
  }

  // R3 · `modifies a`, `old(a[k])` and a cell update `a[i] := a[i].(f := v)` change the CONTEXT.
  // `modifies a` lets the method write a's cells; `old(a[k])` is cell k when the method started
  // (the index k is read now, the cell then). After the update, cell i has the new field value and
  // its other fields, and every other cell, are unchanged.
  method R3_cell(a: array<Card>, i: int)
    requires 0 <= i < a.Length
    modifies a
    ensures !a[i].active
  {
    a[i] := a[i].(active := false);
    // ? assert a[i].room == old(a[i]).room;
    // ? assert forall k :: 0 <= k < a.Length && k != i ==> a[k] == old(a[k]);
    // ? assert a[i] == old(a[i]);
  }

  // R4 · a loop that rewrites the array in place needs two invariants about old(a[k]), and both
  // change the GOAL LIST. A loop that writes a forgets every cell of a at the loop head, so:
  //   the visited cells are what the postcondition says    (the postcondition with i for a.Length)
  //   the cells not yet visited are untouched              (a[k] == old(a[k]) for i <= k)
  // Without the second, the body cannot read old(a[i]) out of a[i].
  method R4_renumber(a: array<Card>)
    modifies a
    ensures forall k :: 0 <= k < a.Length ==> a[k] == old(a[k]).(guest := old(a[k]).guest + 1)
  {
    for i := 0 to a.Length
      invariant forall k :: 0 <= k < i ==> a[k] == old(a[k]).(guest := old(a[k]).guest + 1)   // ◀ R4
      invariant forall k :: i <= k < a.Length ==> a[k] == old(a[k])                          // ◀ R4
    {
      a[i] := a[i].(guest := a[i].guest + 1);
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 + R3: revoke the key of room r. Find the card that opens r, leave the scan
  // there, and deactivate it after the loop. Afterwards no card opens r: either none did (the
  // invariant) or the one found was the only one (OneKey before the write). The write comes after
  // the loop, so every other card is unchanged with no invariant.
  method W1_revoke(a: array<Card>, r: int)
    requires OneKey(a)
    modifies a
    ensures forall k :: 0 <= k < a.Length ==> !Opens(a[k], r)
    ensures forall k :: 0 <= k < a.Length && !Opens(old(a[k]), r) ==> a[k] == old(a[k])
  {
    var j := -1;
    for i := 0 to a.Length
      invariant forall k :: 0 <= k < i ==> !Opens(a[k], r)   // ◀ W1
    {
      if Opens(a[i], r) {
        j := i;
        break;
      }
    }
    // ? assert j == -1 || (0 <= j < a.Length && Opens(a[j], r));
    if j != -1 {
      a[j] := a[j].(active := false);
    }
  }

  // W2 · R3 + R4: rebook room r for guest g. Every card that opens r now belongs to g; every
  // other card stays. Agree holds for the updated ghost map booked[r := g] with no step: the
  // cards rewritten have room r, and the other active cards have other rooms, where the two maps
  // agree.
  method W2_rebook(a: array<Card>, ghost booked: map<int, int>, r: int, g: int)
    requires Agree(a, booked)
    modifies a
    ensures Agree(a, booked[r := g])
    ensures forall k :: 0 <= k < a.Length ==> a[k] == if Opens(old(a[k]), r) then old(a[k]).(guest := g) else old(a[k])
  {
    for i := 0 to a.Length
      invariant forall k :: 0 <= k < i ==> a[k] == if Opens(old(a[k]), r) then old(a[k]).(guest := g) else old(a[k])   // ◀ W2
      invariant forall k :: i <= k < a.Length ==> a[k] == old(a[k])                                                 // ◀ W2
    {
      if Opens(a[i], r) {
        a[i] := a[i].(guest := g);
      }
    }
    // ? assert Agree(a, booked[r := g]);
  }
}
