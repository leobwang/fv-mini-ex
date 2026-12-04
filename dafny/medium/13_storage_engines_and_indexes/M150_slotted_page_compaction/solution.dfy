// M150 | Slotted page compaction keeps RowIds stable | 15-20 min | datatypes, ghost sum, induction lemma, decreases, loop invariants, slice assembly, slotted page, compaction
// GOAL
//   A slotted page, as in the insert problem: PageSize = 32 cells of data, a slot directory slots
//   and a free pointer free. Entry i is Live(off, len) (slot i's record is data[off..off+len]) or
//   Dead (unused). The slot number i is the record's RowId: indexes store it, so it must never
//   change. Records sit in [free, 32); the directory costs 2 cells per entry, so
//   2*|slots| <= free. PageOk(p) says this, plus: live records are pairwise disjoint. Read(p, i)
//   is slot i's record. Deletes leave holes between records; compaction removes them.
//   LiveBytes(s, n) is the total length of the live entries among s[0], ..., s[n-1]. A valid page's
//   live records are disjoint and lie in [free, 32), so they add up to at most 32 - free; that
//   fact is given as the second requires, so you do not have to prove it.
//   Write Compact(p). It returns a page p' with the same number of entries, the same entries Dead,
//   and the live records packed against the end of the page in slot order: the first live
//   record ends at 32, the next live one ends where the previous one starts, and so on, so live
//   slot i starts at 32 - LiveBytes(p.slots, i + 1), and p'.free is
//   32 - LiveBytes(p.slots, |p.slots|). Every live
//   slot reads the same record as before: same RowId, same bytes, only the offset moved.
//   PageOk, LiveBytes and Read are ghost: code cannot call them.
//
// GUIDE
//   Entries R1–R5: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method below has a SKELETON: the order in which those entries are used.

/* SKELETON · Compact
  0. Write a helper lemma first: LiveBytes(s, k) <= LiveBytes(s, |s|) for every k <= |s|.
     It needs an induction that counts k UP to |s|: a `decreases` and a recursive call.         R2
     (LiveBytes(s, k + 1) unfolds with no step to LiveBytes(s, k) plus slot k's length if it is
     Live, else 0.)                                                                             R1
  1. Start p' as an empty page: 32 zero cells, no entries, free = 32. A while loop over i from 0
     re-inserts slot i into p' each pass, so after the loop p' is the answer.
  2. Invariants: the ensures with |p.slots| replaced by i, in the ensures' order, after the
     bound i <= |p.slots|. So: |p'.slots| == i; p'.free == 32 - LiveBytes(p.slots, i);
     PageOk(p'); the same entries Dead; live slot k placed at …; Read(p', k) == Read(p, k).
     PageOk(p') must come before the Read invariant: Read requires it.                          R4
  3. In the body, first call the lemma at i + 1. It is the only source of "the record about to
     go in still lies at or above p.free": the slice p'.data[..start] stays in range and the
     directory still fits below the new free pointer.                                           R3
  4. Look at slot i (a match binds off and len).                                                R5
       Live: start = p'.free - len; data: the cells below start, then p.data[off..off+len],
             then the cells from p'.free on (the insert problem's slice assembly); append
             Live(start, len); free becomes start.
       Dead: append Dead and change nothing else (a datatype update p'.(slots := …)).           R5
     The Read invariant then needs no step: every record already placed lies at or above the
     old p'.free (PageOk(p')), and the slice assembly leaves those cells alone.
  Checkpoints. Without the lemma call: "this invariant could not be proved to be maintained by
  the loop" on PageOk(p') (related location: 2 * |p.slots| <= p.free), and "upper bound below
  lower bound or above length of sequence" on the data assembly. With PageOk(p') written below
  the Read invariant: "function precondition could not be proved" on the Read invariant (related
  location: Read's requires); without PageOk(p') at all, also "a postcondition could not be
  proved on this return path" on ensures PageOk(p'). Without the "same entries Dead" invariant
  (4 errors): "destructor 'off' can only be applied to datatype values constructed by 'Live'"
  in the placement invariant; the postcondition error on the Dead? ensures; and on the Read
  invariant both "function precondition could not be proved" (related location: p.slots[i].Live?
  in Read's requires) and "could not be proved to be maintained by the loop". Appending nothing
  for a Dead entry: the invariant |p'.slots| == i is not maintained. Without `decreases` in the
  lemma: "cannot prove termination; try supplying a decreases clause" at its recursive call.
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

ghost function LiveBytes(s: seq<Slot>, n: nat): nat
  requires n <= |s|
{ if n == 0 then 0 else LiveBytes(s, n - 1) + (if s[n - 1].Live? then s[n - 1].len else 0) }

method Compact(p: Page) returns (p': Page)
  requires PageOk(p)
  requires LiveBytes(p.slots, |p.slots|) <= PageSize - p.free
  ensures |p'.slots| == |p.slots|
  ensures p'.free == PageSize - LiveBytes(p.slots, |p.slots|)
  ensures PageOk(p')
  ensures forall i :: 0 <= i < |p.slots| ==> (p'.slots[i].Dead? <==> p.slots[i].Dead?)
  ensures forall i :: 0 <= i < |p.slots| && p.slots[i].Live? ==>
            p'.slots[i].off == PageSize - LiveBytes(p.slots, i + 1) && p'.slots[i].len == p.slots[i].len
  ensures forall i :: 0 <= i < |p.slots| && p.slots[i].Live? ==> Read(p', i) == Read(p, i)
// END SPEC
{
  p' := Page(seq(PageSize, _ => 0), [], PageSize);
  var i := 0;
  while i < |p.slots|
    invariant i <= |p.slots| && |p'.slots| == i
    invariant p'.free == PageSize - LiveBytes(p.slots, i)
    invariant PageOk(p')
    invariant forall k :: 0 <= k < i ==> (p'.slots[k].Dead? <==> p.slots[k].Dead?)
    invariant forall k :: 0 <= k < i && p.slots[k].Live? ==>
                p'.slots[k].off == PageSize - LiveBytes(p.slots, k + 1) && p'.slots[k].len == p.slots[k].len
    invariant forall k :: 0 <= k < i && p.slots[k].Live? ==> Read(p', k) == Read(p, k)
  {
    // WHY: only the lemma shows that the record about to go in stays at or above p.free.
    PrefixLe(p.slots, i + 1);
    match p.slots[i] {
      case Live(off, len) =>
        var start := p'.free - len;
        p' := Page(p'.data[..start] + p.data[off .. off + len] + p'.data[p'.free..],
                   p'.slots + [Live(start, len)], start);
      case Dead =>
        p' := p'.(slots := p'.slots + [Dead]);
    }
    i := i + 1;
  }
}

lemma PrefixLe(s: seq<Slot>, k: nat)
  requires k <= |s|
  ensures LiveBytes(s, k) <= LiveBytes(s, |s|)
  decreases |s| - k
{
  if k < |s| {
    PrefixLe(s, k + 1);
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Compaction is the insert problem run once per slot, into an empty page: re-insert every live
    record in slot order and keep every Dead entry Dead. The loop's invariants are the ensures
    with |p.slots| replaced by i (R4: PageOk(p') before the Read invariant).
H2. The free pointer of the page being built is 32 - LiveBytes(p.slots, i). To know that it
    stays at or above p.free you need LiveBytes(p.slots, i + 1) <= LiveBytes(p.slots, |p.slots|):
    a lemma by induction on k counting up (R2), called in the loop body (R3).
H3. lemma PrefixLe(s: seq<Slot>, k: nat) requires k <= |s|
      ensures LiveBytes(s, k) <= LiveBytes(s, |s|) decreases |s| - k
    { if k < |s| { PrefixLe(s, k + 1); } }
    Live(off, len): var start := p'.free - len;
      p' := Page(p'.data[..start] + p.data[off .. off + len] + p'.data[p'.free..],
                 p'.slots + [Live(start, len)], start);
*/
