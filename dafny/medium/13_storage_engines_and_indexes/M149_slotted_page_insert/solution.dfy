// M149 | Slotted page insert | 10-15 min | datatypes, search loop, seq update and append, slice assembly, frame postcondition, slotted page
// GOAL
//   A slotted page, the page layout of most row stores: PageSize = 32 cells of data, a slot
//   directory slots and a free pointer free. Entry i is Live(off, len) (slot i's record is
//   data[off..off+len]) or Dead (unused: its record was deleted and nothing refers to slot i any
//   more; the entry stays, so the other slot numbers, which are the RowIds, never shift). Records
//   sit in [free, 32); the directory costs 2 cells per entry below them, so 2*|slots| <= free.
//   PageOk(p) says this, plus: live records are pairwise disjoint. Read(p, i) is slot i's record.
//   Write Insert(p, rec) for a nonempty record rec. It returns the new page p', the slot number
//   slot (the FIRST Dead entry, or a new entry at the end) and a flag ok, true exactly when the
//   directory after the insert (2 cells per entry) plus rec fits below the old free pointer, in
//   the cells [0, p.free). If not, p' is p. If ok: free drops by |rec|, rec fills the cells
//   [p'.free, p.free), every other cell and every other entry is unchanged, and every old live
//   slot reads the same. PageOk and Read are ghost: code cannot call them.
//
// GUIDE
//   Entries R1–R4: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method below has a SKELETON: the order in which those entries are used.

/* SKELETON · Insert
  1. Find the entry to use: i from 0, a while loop that runs while slot i exists and is Live. R1
  2. Two invariants:
       i stays in range:                    i <= |p.slots|                                  R1
       every entry passed so far is Live:   forall k :: 0 <= k < i ==> …                     R2
     After the loop, the negated guard says: i == |p.slots|, or slot i is Dead. slot is i.
  3. The fit check, in code: the directory after the insert has |p.slots| entries if you reuse
     slot i and |p.slots| + 1 if you append, 2 cells each. If that plus |rec| exceeds p.free,
     return p, slot and false.
  4. Build the new page. The record's first cell is start = p.free - |rec|.
       data:  the cells below start, then rec, then the cells from p.free on                 R4
       slots: slot i replaced by Live(start, |rec|), or that entry appended                   R3
       free:  start
     The frame ensures (no cell outside [p'.free, p.free) changes) then needs no step: R4's
     slice assembly gives it. Every old live record lies at or above p.free, so the last ensures
     (old live slots read the same) follows from it.
  Checkpoints. Without the R2 invariant: one error, "a postcondition could not be proved on this
  return path", on the ensures that every entry before slot is Live. Without the R1 invariant:
  "index out of range" in the R2 invariant, and that postcondition error on slot <= |p.slots|.
  Counting 2 cells for a new entry even when you reuse slot i, or none when you append: the
  postcondition error on `ok <==> …`. Zeroing the cells below start instead of keeping
  p.data[..start]: the postcondition error on the frame ensures.
*/

// BEGIN SPEC
const PageSize: nat := 32

datatype Slot = Live(off: nat, len: nat) | Dead
datatype Page = Page(data: seq<int>, slots: seq<Slot>, free: nat)

ghost predicate InRecordArea(p: Page, s: Slot)
  requires s.Live?
{ p.free <= s.off && s.off + s.len <= PageSize }

ghost predicate Disjoint(a: Slot, b: Slot)
  requires a.Live? && b.Live?
{ a.off + a.len <= b.off || b.off + b.len <= a.off }

ghost predicate PageOk(p: Page) {
  && |p.data| == PageSize
  && 2 * |p.slots| <= p.free <= PageSize
  && (forall i :: 0 <= i < |p.slots| && p.slots[i].Live? ==> InRecordArea(p, p.slots[i]))
  && (forall i, j :: 0 <= i < j < |p.slots| && p.slots[i].Live? && p.slots[j].Live? ==>
        Disjoint(p.slots[i], p.slots[j]))
}

ghost function Read(p: Page, i: nat): seq<int>
  requires PageOk(p) && i < |p.slots| && p.slots[i].Live?
{ p.data[p.slots[i].off .. p.slots[i].off + p.slots[i].len] }

method Insert(p: Page, rec: seq<int>) returns (p': Page, slot: nat, ok: bool)
  requires PageOk(p) && |rec| > 0
  ensures slot <= |p.slots|
  ensures forall k :: 0 <= k < slot ==> p.slots[k].Live?
  ensures slot < |p.slots| ==> p.slots[slot].Dead?
  ensures ok <==> 2 * (if slot < |p.slots| then |p.slots| else |p.slots| + 1) + |rec| <= p.free
  ensures !ok ==> p' == p
  ensures ok ==> PageOk(p')
  ensures ok ==> |p'.slots| == if slot < |p.slots| then |p.slots| else |p.slots| + 1
  ensures ok ==> p'.free == p.free - |rec| && p'.slots[slot] == Live(p'.free, |rec|)
  ensures ok ==> Read(p', slot) == rec
  ensures ok ==> forall i :: 0 <= i < |p.slots| && i != slot ==> p'.slots[i] == p.slots[i]
  ensures ok ==> forall k :: 0 <= k < PageSize && !(p'.free <= k < p.free) ==> p'.data[k] == p.data[k]
  ensures ok ==> forall i :: 0 <= i < |p.slots| && p.slots[i].Live? ==> Read(p', i) == Read(p, i)
// END SPEC
{
  var i := 0;
  while i < |p.slots| && p.slots[i].Live?
    invariant i <= |p.slots|
    invariant forall k :: 0 <= k < i ==> p.slots[k].Live?
  {
    i := i + 1;
  }
  slot := i;
  // WHY: a new entry costs 2 directory cells; reusing a Dead entry costs none.
  var header := if i < |p.slots| then 2 * |p.slots| else 2 * (|p.slots| + 1);
  if header + |rec| > p.free {
    return p, slot, false;
  }
  var start := p.free - |rec|;
  var data := p.data[..start] + rec + p.data[p.free..];
  var slots := if i < |p.slots| then p.slots[i := Live(start, |rec|)] else p.slots + [Live(start, |rec|)];
  p', ok := Page(data, slots, start), true;
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. slot is the result of a search: the first Dead entry, or |p.slots| if there is none (W1).
    The record goes right below the old free pointer, and only those |rec| cells change.
H2. The search loop needs a bound invariant (R1) and "every entry passed is Live" (R2). The fit
    check counts the directory AFTER the insert. Build data by slice assembly (R4) and slots by
    update or append (R3); the frame ensures and the old records then need no further step.
H3. invariant i <= |p.slots|   invariant forall k :: 0 <= k < i ==> p.slots[k].Live?
    var header := if i < |p.slots| then 2 * |p.slots| else 2 * (|p.slots| + 1);
*/
