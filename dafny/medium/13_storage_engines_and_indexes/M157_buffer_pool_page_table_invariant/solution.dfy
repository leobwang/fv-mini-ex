// M157 | Buffer pool: page table and frames stay in sync | 10-15 min | data invariant, inductive invariant, ghost predicate, map lookup guard, abstraction function, map comprehension, buffer pool
// GOAL
//   A buffer pool keeps copies of disk pages in F = 3 memory frames. A page is named by its
//   PageId, a nat; the disk is a map from PageId to the page's content, one int per page. Frame i
//   is Free, or Holds(pid, data, dirty, pins): a copy of page pid with content data; dirty means
//   data was changed in memory and not yet written back to disk; pins counts the users currently
//   working on the page (a pinned page may not be evicted). The page table pt maps a PageId to
//   the frame that holds it, so a lookup never scans the frames. WF(p) says the pool has exactly
//   F frames and pt points the right way: every page in pt is on disk, and pt[q] names a frame
//   below F that holds page q. View(p) is what a reader sees: for each disk page, the copy in the
//   frame pt names, else the disk. The steps are frozen functions: Load puts a disk page q that
//   is not yet in pt into a Free frame i (clean, pinned once) and adds pt[q := i]; Pin adds one
//   pin to a page that is in pt (a second user, or a hit on a resident page); Write changes a
//   pinned page's copy and marks it dirty; Unpin drops one pin; Evict empties an unpinned frame
//   i, writes its copy back to disk only if it is dirty, and removes the page it holds from pt.
//   Write the body of the ghost predicate Inv: an invariant of every pool these steps reach from
//   Init (F frames, all Free, pt empty). The frozen lemmas test it, and their bodies are empty,
//   so each must follow from Inv by itself: Inv gives WF; Init gives Inv; each step keeps Inv;
//   Load, Pin, Unpin and Evict leave View unchanged, and Write changes exactly page q of View.
//   WF, View, Init and Inv are ghost: code cannot call them.
//
// GUIDE
//   Entries R1–R3, W1: one per construct, each an experiment (toggle its step or uncomment its
//   probes, and see what the verifier reports).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The predicate below has a SKELETON: the order in which those entries are used.

// BEGIN SPEC
const F: nat := 3

datatype Frame = Free | Holds(pid: nat, data: int, dirty: bool, pins: nat)
datatype Pool = Pool(disk: map<nat, int>, frames: seq<Frame>, pt: map<nat, nat>)

ghost predicate WF(p: Pool) {
  && |p.frames| == F
  && (forall q :: q in p.pt ==>
        && q in p.disk
        && p.pt[q] < F
        && p.frames[p.pt[q]].Holds?
        && p.frames[p.pt[q]].pid == q)
}

ghost function View(p: Pool): map<nat, int> {
  map q | q in p.disk ::
    if q in p.pt && p.pt[q] < |p.frames| && p.frames[p.pt[q]].Holds?
    then p.frames[p.pt[q]].data
    else p.disk[q]
}

ghost predicate Init(p: Pool) {
  |p.frames| == F && p.pt == map[] && forall i :: 0 <= i < F ==> p.frames[i].Free?
}

ghost predicate CanLoad(p: Pool, i: nat, q: nat) {
  i < |p.frames| && p.frames[i].Free? && q in p.disk && q !in p.pt
}

function Load(p: Pool, i: nat, q: nat): Pool
  requires CanLoad(p, i, q)
{
  Pool(p.disk, p.frames[i := Holds(q, p.disk[q], false, 1)], p.pt[q := i])
}

ghost predicate Resident(p: Pool, q: nat) {
  q in p.pt && p.pt[q] < |p.frames| && p.frames[p.pt[q]].Holds?
}

function Pin(p: Pool, q: nat): Pool
  requires Resident(p, q)
{
  var i := p.pt[q];
  Pool(p.disk, p.frames[i := p.frames[i].(pins := p.frames[i].pins + 1)], p.pt)
}

ghost predicate Pinned(p: Pool, q: nat) {
  q in p.pt && p.pt[q] < |p.frames| && p.frames[p.pt[q]].Holds? && p.frames[p.pt[q]].pins > 0
}

function Write(p: Pool, q: nat, v: int): Pool
  requires Pinned(p, q)
{
  var i := p.pt[q];
  Pool(p.disk, p.frames[i := p.frames[i].(data := v, dirty := true)], p.pt)
}

function Unpin(p: Pool, q: nat): Pool
  requires Pinned(p, q)
{
  var i := p.pt[q];
  Pool(p.disk, p.frames[i := p.frames[i].(pins := p.frames[i].pins - 1)], p.pt)
}

ghost predicate CanEvict(p: Pool, i: nat) {
  i < |p.frames| && p.frames[i].Holds? && p.frames[i].pins == 0
}

function Evict(p: Pool, i: nat): Pool
  requires CanEvict(p, i)
{
  var f := p.frames[i];
  Pool(if f.dirty then p.disk[f.pid := f.data] else p.disk, p.frames[i := Free], p.pt - {f.pid})
}
// END SPEC

/* SKELETON · Inv
  Inv is a conjunction, one conjunct per line with a leading &&, so a line can be commented out.
  There is no proof code to write: the lemmas after Inv have frozen empty bodies, and each one
  that fails names, in its error, the conjunct to add or fix.
  1. Inv must give WF (InvWF): the first conjunct is WF(p). With WF alone every lemma but one
     verifies: WF is already kept by every step.                                                  R2
  2. Evict deletes pt[pid] for the pid it finds IN FRAME i, and View then reads that page from
     disk. So the other direction of the page table is needed: every frame that holds a page is
     the frame pt names for it. Shape: forall i :: 0 <= i < |p.frames| && p.frames[i].Holds? ==>
     … Guard the lookup: say the pid is a key of pt before you read pt at it.                 R1, W1
  3. When a clean frame is evicted nothing is written back, and View(p)[pid] changes from the
     frame's copy to the disk's value. So: a frame that holds a page and is not dirty has exactly
     the disk's content for that page. Guard the disk lookup too (the pid is a key of disk).      R3
  4. No step for the rest: InitInv, every "Inv is kept" ensures and every View ensures then
     verify with the empty bodies, including View(Write(p, q, v)) == View(p)[q := v]. PinOk
     verifies at every checkpoint below, even with Inv := true.
  Checkpoints (an error is "a postcondition could not be proved on this return path" unless
  quoted otherwise; ./check shows only the last 25 lines, ./check -v all of them). WF(p) alone:
  one error, on EvictOk's ensures View(Evict(p, i)) == View(p). Steps 1 and 3 without step 2:
  that error, plus one on ensures Inv(Evict(p, i)) with the related location "this proposition
  could not be proved" at the step-3 conjunct (two frames can hold the same page, and writing
  back the dirty one changes the disk under the clean one). Steps 1 and 2 without step 3: the
  View error on EvictOk only. Steps 2 and 3 without step 1: five errors, two in InvWF (related
  locations |p.frames| == F and the forall of WF) and the View ensures of LoadOk, WriteOk and
  EvictOk. The pt lookup in step 2 without its guard: "element might not be in domain" at that
  lookup in Inv, plus three postcondition errors in LoadOk and EvictOk; fix the first one first.
  Inv := false: one error, in InitInv, related location at false.
*/

// BEGIN SPEC
ghost predicate Inv(p: Pool)
// END SPEC
{
  && WF(p)
  && (forall i :: 0 <= i < |p.frames| && p.frames[i].Holds? ==>
        p.frames[i].pid in p.pt && p.pt[p.frames[i].pid] == i)
  // WHY: with no write-back, Evict changes View(p)[pid] from the frame's copy to the disk value.
  && (forall i :: 0 <= i < |p.frames| && p.frames[i].Holds? && !p.frames[i].dirty ==>
        p.frames[i].pid in p.disk && p.frames[i].data == p.disk[p.frames[i].pid])
}

// BEGIN SPEC
lemma InvWF(p: Pool)
  requires Inv(p)
  ensures WF(p)
{}

lemma InitInv(p: Pool)
  requires Init(p)
  ensures Inv(p)
{}

lemma LoadOk(p: Pool, i: nat, q: nat)
  requires Inv(p) && CanLoad(p, i, q)
  ensures Inv(Load(p, i, q))
  ensures View(Load(p, i, q)) == View(p)
{}

lemma PinOk(p: Pool, q: nat)
  requires Inv(p) && Resident(p, q)
  ensures Inv(Pin(p, q))
  ensures View(Pin(p, q)) == View(p)
{}

lemma WriteOk(p: Pool, q: nat, v: int)
  requires Inv(p) && Pinned(p, q)
  ensures Inv(Write(p, q, v))
  ensures View(Write(p, q, v)) == View(p)[q := v]
{}

lemma UnpinOk(p: Pool, q: nat)
  requires Inv(p) && Pinned(p, q)
  ensures Inv(Unpin(p, q))
  ensures View(Unpin(p, q)) == View(p)
{}

lemma EvictOk(p: Pool, i: nat)
  requires Inv(p) && CanEvict(p, i)
  ensures Inv(Evict(p, i))
  ensures View(Evict(p, i)) == View(p)
{}
// END SPEC

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Run the stub with ./check -v dafny M157 (plain ./check shows only the last 25 lines, which
    hide InvWF) and read which lemmas fail: InvWF wants WF(p) as a conjunct. Then only EvictOk
    is left, so think about what Evict does: it removes pt[pid] for the pid stored in the frame,
    and writes nothing back when the frame is clean (R2, R3).
H2. Two conjuncts beyond WF. The page table must point back: a frame holding pid is the frame
    pt names for pid (R1's guarded shape, W1). A clean frame is a faithful copy of its disk page
    (R3's "dropping an entry that equals the backing value leaves the view unchanged").
H3. && (forall i :: 0 <= i < |p.frames| && p.frames[i].Holds? ==>
          p.frames[i].pid in p.pt && p.pt[p.frames[i].pid] == i)
    The clean conjunct has the same shape, with !p.frames[i].dirty added to the guard.
*/
