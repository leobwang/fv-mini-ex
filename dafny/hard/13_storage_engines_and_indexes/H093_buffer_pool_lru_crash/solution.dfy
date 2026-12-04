// H093 | Buffer pool with LRU, pins and crash safety | 30-60 min | argmin loop, tie-break, sentinel, early return, loop over a record, ghost view as invariant, page table, logical clock, crash model, buffer pool
// GOAL
//   A buffer pool keeps copies of disk pages in F = |frames| >= 1 memory frames (M157 had F = 3).
//   A page is named by its PageId, a nat; disk maps a PageId to the page's content, one int.
//   Frame i is Free, or Holds(pid, data, dirty, pins, lastUse): a copy of page pid with content
//   data; dirty means data was changed in memory and not yet written back to disk; pins counts
//   the users working on the page (a pinned page may not be evicted); lastUse is the clock value
//   at its last access. clock is a logical clock: a successful Fetch stamps its frame with clock
//   and adds 1 to it. The page table pt maps a PageId to the frame that holds it. Inv is M157's
//   invariant for F frames plus "every lastUse < clock". View(p) is what a reader sees: for each
//   disk page, the copy in the frame pt names, else the disk. Unpinned(f) is "Holds with pins 0".
//   Write three methods. Victim(fs) picks the frame a miss uses (IsVictim): the FIRST Free frame;
//   if there is none, the Unpinned frame with the least lastUse (LRU: least recently used), ties
//   to the lowest index; if every frame is pinned, -1. Fetch(p, pid) pins page pid and returns
//   Some(frame): on a hit (pid in pt) it adds a pin and stamps the frame; on a miss it empties
//   Victim's frame (writing its page back to disk if dirty) and loads pid there, clean, with one
//   pin; if Victim is -1 it changes nothing and returns None (Option is defined here: there is no
//   standard library). FlushAll(p) writes every dirty frame back and marks it clean. Crash(p) is a
//   power failure: frames, page table and clock are volatile and lost, the disk is durable and
//   kept. A restarted pool is Crash(p): every frame Free and pt empty, so View(Crash(p)) is the
//   disk and there is nothing to recover. So "a crash after FlushAll loses nothing" is
//   View(Crash(p')) == View(p). Write, Unpin and
//   CrashLosesOnlyDirty (a crash changes View only at pages held by dirty frames) are given: the
//   verifier proves them with no step. Inv, View and the victim predicates are ghost: code cannot
//   call them. Unpinned, WriteBack and Clean are compiled: code can.
//
// GUIDE
//   Entries R1–R6, W1, W2: one per construct, each an experiment (toggle its step, see the error
//   it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each method below has a SKELETON: the order in which those entries are used.

// BEGIN SPEC
datatype Option<T> = None | Some(value: T)

datatype Frame = Free | Holds(pid: nat, data: int, dirty: bool, pins: nat, lastUse: nat)
datatype Pool = Pool(disk: map<nat, int>, frames: seq<Frame>, pt: map<nat, nat>, clock: nat)

ghost predicate Inv(p: Pool) {
  && |p.frames| >= 1
  && (forall q :: q in p.pt ==>
        && q in p.disk
        && p.pt[q] < |p.frames|
        && p.frames[p.pt[q]].Holds?
        && p.frames[p.pt[q]].pid == q)
  && (forall i :: 0 <= i < |p.frames| && p.frames[i].Holds? ==>
        p.frames[i].pid in p.pt && p.pt[p.frames[i].pid] == i)
  && (forall i :: 0 <= i < |p.frames| && p.frames[i].Holds? && !p.frames[i].dirty ==>
        p.frames[i].pid in p.disk && p.frames[i].data == p.disk[p.frames[i].pid])
  && (forall i :: 0 <= i < |p.frames| && p.frames[i].Holds? ==> p.frames[i].lastUse < p.clock)
}

ghost function View(p: Pool): map<nat, int> {
  map q | q in p.disk ::
    if q in p.pt && p.pt[q] < |p.frames| && p.frames[p.pt[q]].Holds?
    then p.frames[p.pt[q]].data
    else p.disk[q]
}

predicate Unpinned(f: Frame) {
  f.Holds? && f.pins == 0
}

function WriteBack(d: map<nat, int>, f: Frame): map<nat, int> {
  if f.Holds? && f.dirty then d[f.pid := f.data] else d
}

function Clean(f: Frame): Frame {
  if f.Holds? then f.(dirty := false) else f
}

function Write(p: Pool, i: nat, v: int): Pool
  requires Inv(p) && i < |p.frames| && p.frames[i].Holds? && p.frames[i].pins > 0
  ensures Inv(Write(p, i, v)) && View(Write(p, i, v)) == View(p)[p.frames[i].pid := v]
{
  p.(frames := p.frames[i := p.frames[i].(data := v, dirty := true)])
}

function Unpin(p: Pool, i: nat): Pool
  requires Inv(p) && i < |p.frames| && p.frames[i].Holds? && p.frames[i].pins > 0
  ensures Inv(Unpin(p, i)) && View(Unpin(p, i)) == View(p)
{
  p.(frames := p.frames[i := p.frames[i].(pins := p.frames[i].pins - 1)])
}

function Crash(p: Pool): Pool {
  Pool(p.disk, seq(|p.frames|, _ => Free), map[], 0)
}

lemma CrashLosesOnlyDirty(p: Pool, q: nat)
  requires Inv(p) && q in p.disk
  requires forall i :: 0 <= i < |p.frames| && p.frames[i].Holds? && p.frames[i].pid == q ==>
             !p.frames[i].dirty
  ensures View(Crash(p))[q] == View(p)[q]
{}
// END SPEC

/* SKELETON · Victim
  1. v := -1, meaning "no candidate yet", and one loop: for i := 0 to |fs|.                  R3
  2. First in the body: a Free frame is the answer at once, return i;. The ensures are goals
     at that return, so the loop must already know that no frame before i is Free.           R4
  3. Then take frame i if it is Unpinned and beats v: v == -1, or a STRICTLY smaller lastUse
     (on a tie the earlier frame stays).                                              R1, R2, R3
  4. Six invariants, in words (shape: invariant v >= 0 ==> forall k :: 0 <= k < … ==> …):
       v is -1 or a frame already passed: -1 <= v < i (the others read fs[v])
       every frame before i Holds                                                             R4
       v == -1: every frame before i is pinned                                                R3
       v >= 0: fs[v] is Unpinned
       v >= 0: fs[v].lastUse <= that of every Unpinned frame before i                        R1
       v >= 0: fs[v].lastUse <  that of every Unpinned frame before v                        R2
     W1 is steps 1, 3 and 4 on bikes, without the Free frames.                               W1
  5. No step after the loop: at i = |fs| the invariants give every conjunct of IsVictim.
  Checkpoints (each error is "a postcondition could not be proved on this return path" with
  related locations ensures IsVictim(fs, v) and "this proposition could not be proved" at the
  IsVictim or LeastRecent conjunct named, unless quoted otherwise). Without the range
  invariant: "index out of range" in the three invariants that read fs[v]. Without "every
  frame before i Holds": at return i; (v >= 0 ==> NoFreeBefore(fs, v)), at the end of the
  method (AllPinned, and the conjunct with NoFreeBefore(fs, |fs|)), and "destructor 'pins'
  can only be applied to datatype values constructed by 'Holds'" in the pinned invariant.
  Without the pinned invariant: at the end (v == -1 ==> AllPinned(fs)), and "this invariant
  could not be proved to be maintained by the loop" on the last two. Without the <= invariant:
  at the end (LeastRecent's first forall) and "maintained" on the last one. Without the <
  invariant: at the end (LeastRecent's second forall). Taking a tie (<= in the test):
  "maintained" on the < invariant. No early return: "maintained" on "every frame before i
  Holds".
*/

// BEGIN SPEC
ghost predicate AllPinned(fs: seq<Frame>) {
  forall k :: 0 <= k < |fs| ==> fs[k].Holds? && fs[k].pins > 0
}

ghost predicate NoFreeBefore(fs: seq<Frame>, n: int) {
  forall k :: 0 <= k < n && k < |fs| ==> fs[k].Holds?
}

ghost predicate LeastRecent(fs: seq<Frame>, v: nat)
  requires v < |fs| && fs[v].Holds?
{
  && (forall k :: 0 <= k < |fs| && Unpinned(fs[k]) ==> fs[v].lastUse <= fs[k].lastUse)
  && (forall k :: 0 <= k < v && Unpinned(fs[k]) ==> fs[v].lastUse < fs[k].lastUse)
}

ghost predicate IsVictim(fs: seq<Frame>, v: int) {
  && -1 <= v < |fs|
  && (v == -1 ==> AllPinned(fs))
  && (v >= 0 ==> NoFreeBefore(fs, v))
  && (v >= 0 && fs[v].Holds? ==> NoFreeBefore(fs, |fs|) && Unpinned(fs[v]) && LeastRecent(fs, v))
}

method Victim(fs: seq<Frame>) returns (v: int)
  ensures IsVictim(fs, v)
// END SPEC
{
  v := -1;
  for i := 0 to |fs|
    invariant -1 <= v < i
    invariant forall k :: 0 <= k < i ==> fs[k].Holds?
    invariant v == -1 ==> forall k :: 0 <= k < i ==> fs[k].pins > 0
    invariant v >= 0 ==> Unpinned(fs[v])
    invariant v >= 0 ==> forall k :: 0 <= k < i && Unpinned(fs[k]) ==> fs[v].lastUse <= fs[k].lastUse
    // WHY: the update below is strict (<), so on a tie the earlier frame stays.
    invariant v >= 0 ==> forall k :: 0 <= k < v && Unpinned(fs[k]) ==> fs[v].lastUse < fs[k].lastUse
  {
    if fs[i].Free? {
      return i;
    }
    if Unpinned(fs[i]) && (v == -1 || fs[i].lastUse < fs[v].lastUse) {
      v := i;
    }
  }
}

// MILESTONE (optional: change or delete)
function Evict(p: Pool, i: nat): Pool
  requires Inv(p) && i < |p.frames| && (p.frames[i].Free? || Unpinned(p.frames[i]))
  ensures Inv(Evict(p, i)) && View(Evict(p, i)) == View(p)
  ensures Evict(p, i).frames == p.frames[i := Free] && Evict(p, i).clock == p.clock
  ensures Evict(p, i).disk == WriteBack(p.disk, p.frames[i])
{
  var f := p.frames[i];
  if f.Free? then p
  else Pool(WriteBack(p.disk, f), p.frames[i := Free], p.pt - {f.pid}, p.clock)
}

// MILESTONE (optional: change or delete)
function Load(p: Pool, i: nat, q: nat): Pool
  requires Inv(p) && i < |p.frames| && p.frames[i].Free? && q in p.disk && q !in p.pt
  ensures Inv(Load(p, i, q)) && View(Load(p, i, q)) == View(p)
  ensures Load(p, i, q).frames == p.frames[i := Holds(q, p.disk[q], false, 1, p.clock)]
  ensures Load(p, i, q).disk == p.disk && Load(p, i, q).clock == p.clock + 1
{
  Pool(p.disk, p.frames[i := Holds(q, p.disk[q], false, 1, p.clock)], p.pt[q := i], p.clock + 1)
}

/* SKELETON · Fetch
  1. Hit (pid in p.pt): i := p.pt[pid]. Return the pool with frame i updated in two fields
     (pins + 1, lastUse := p.clock) and clock + 1, and Some(i). disk and pt stay.
  2. Miss: v := Victim(p.frames); its ensures is all Fetch's IsVictim ensures needs. If
     v == -1, return p, None. Test v, not AllPinned: AllPinned is ghost.
  3. Empty frame v (milestone Evict): if it Holds, the disk becomes WriteBack(disk, frame), the
     frame Free, and its pid leaves pt (pt - {pid}, as in M157's Evict).
  4. Load pid into frame v (milestone Load): Holds(pid, p.disk[pid], false, 1, p.clock), pid
     enters pt at v, clock + 1. Return that pool and Some(v). The evicted page is another page
     (pid was not in pt), so the old and the written-back disk agree at pid.
  5. No step for the rest: Inv(p'), View(p') == View(p) and "every other frame was used before"
     (Inv says every lastUse < clock) verify once the new pool is right. So do Evict's and
     Load's ensures once their bodies are.
  Checkpoints (each error is "a postcondition could not be proved on this return path", with
  related location the ensures named and "this proposition could not be proved" at the Inv
  conjunct named). Evict keeping p.pt: Evict's ensures Inv(…) && View(…), at Inv's
  forall q :: q in p.pt (a stale entry names a Free frame). Evict without the write-back: that
  ensures (no conjunct: View loses the page's newest data) and the WriteBack ensures. Load
  without pid entering pt: Load's Inv ensures, at the conjunct "a frame that Holds is the one
  pt names". Hit without clock + 1: Fetch's Inv ensures, at "lastUse < clock". Load(p, v, pid)
  without Evict: "function precondition could not be proved" (related location: Load's
  requires). if AllPinned(p.frames) { return p, None; }: rejected before verification with
  three errors at that return, "return statement is not allowed in this context (because it is
  guarded by a specification-only expression)" and, at p and at None, "assignment to non-ghost
  variable is not allowed in this context, because the statement is in a ghost context".
*/

// BEGIN SPEC
method Fetch(p: Pool, pid: nat) returns (p': Pool, r: Option<nat>)
  requires Inv(p) && pid in p.disk
  ensures Inv(p') && View(p') == View(p)
  ensures pid in p.pt ==> r == Some(p.pt[pid])
  ensures pid !in p.pt ==> IsVictim(p.frames, if r.Some? then r.value else -1)
  ensures r.None? ==> p' == p
  ensures r.Some? ==> r.value < |p.frames| && |p'.frames| == |p.frames| && p'.clock == p.clock + 1
  ensures r.Some? ==> p'.frames[r.value].Holds? && p'.frames[r.value].pid == pid
  ensures r.Some? ==> p'.frames[r.value].pins >= 1 && p'.frames[r.value].lastUse == p.clock
  ensures r.Some? ==> forall k :: 0 <= k < |p.frames| && k != r.value ==> p'.frames[k] == p.frames[k]
  ensures r.Some? ==> forall k :: 0 <= k < |p.frames| && k != r.value && p'.frames[k].Holds? ==>
            p'.frames[k].lastUse < p'.frames[r.value].lastUse
  ensures pid in p.pt ==> p'.disk == p.disk
  ensures pid in p.pt ==>
            p'.frames[r.value] == p.frames[r.value].(pins := p.frames[r.value].pins + 1, lastUse := p.clock)
  ensures pid !in p.pt && r.Some? ==> p'.frames[r.value] == Holds(pid, p.disk[pid], false, 1, p.clock)
  ensures pid !in p.pt && r.Some? ==> p'.disk == WriteBack(p.disk, p.frames[r.value])
// END SPEC
{
  if pid in p.pt {
    var i := p.pt[pid];
    var f := p.frames[i];
    return p.(frames := p.frames[i := f.(pins := f.pins + 1, lastUse := p.clock)], clock := p.clock + 1), Some(i);
  }
  var v := Victim(p.frames);
  if v == -1 {
    return p, None;
  }
  p' := Load(Evict(p, v), v, pid);
  r := Some(v);
}

// MILESTONE (optional: change or delete)
function FlushFrame(p: Pool, j: nat): Pool
  requires Inv(p) && j < |p.frames|
  ensures Inv(FlushFrame(p, j)) && View(FlushFrame(p, j)) == View(p)
  ensures FlushFrame(p, j).frames == p.frames[j := Clean(p.frames[j])]
  ensures FlushFrame(p, j).pt == p.pt && FlushFrame(p, j).clock == p.clock
{
  p.(disk := WriteBack(p.disk, p.frames[j]), frames := p.frames[j := Clean(p.frames[j])])
}

/* SKELETON · FlushAll
  1. p' := p, then one loop: for j := 0 to |p.frames|. The body flushes frame j: the disk
     becomes WriteBack(disk, frame j) and the frame Clean(frame j) (milestone FlushFrame).    R5
  2. Five invariants (W2 is this loop on notebooks):                                          W2
       Inv(p'): flushing frame j needs it, and so does the View invariant                    R6
       View(p') == View(p): the loop changes p'.disk, and no other invariant says how        R6
       pt, clock and the number of frames are p's
       every frame before j is Clean(p.frames[k])                                             R5
       every frame from j on is still p.frames[k]: pass j needs to know what it cleans       R5
  3. No step for the last ensures: once every frame is clean, Inv's clean conjunct makes
     View(p') equal p'.disk, and that is View(Crash(p')).
  Checkpoints (each error is "a postcondition could not be proved on this return path" at the
  end of FlushAll, with related location the ensures named, unless quoted otherwise). Without
  Inv(p'): the ensures Inv(p') && View(p') == View(p), twice (at Inv's page-table conjunct and
  its clean conjunct), and "function precondition could not be proved" at the FlushFrame call,
  twice. Without the View invariant: that ensures once, with no conjunct. Without the pt and
  clock invariant: the ensures p'.pt == p.pt && …, "index out of range" in the two frame
  invariants, "this invariant could not be proved to be maintained by the loop" on the
  "from j on" one, and the FlushFrame precondition. Without "before j": the per-frame Clean
  ensures. Without "from j on": "maintained" on "before j".
*/

// BEGIN SPEC
method FlushAll(p: Pool) returns (p': Pool)
  requires Inv(p)
  ensures Inv(p') && View(p') == View(p)
  ensures p'.pt == p.pt && p'.clock == p.clock && |p'.frames| == |p.frames|
  ensures forall k :: 0 <= k < |p.frames| ==> p'.frames[k] == Clean(p.frames[k])
  ensures View(Crash(p')) == View(p)
// END SPEC
{
  p' := p;
  for j := 0 to |p.frames|
    invariant Inv(p')
    invariant View(p') == View(p)
    invariant p'.pt == p.pt && p'.clock == p.clock && |p'.frames| == |p.frames|
    invariant forall k :: 0 <= k < j ==> p'.frames[k] == Clean(p.frames[k])
    invariant forall k :: j <= k < |p.frames| ==> p'.frames[k] == p.frames[k]
  {
    p' := FlushFrame(p', j);
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Three bodies and three milestone functions; once the code is right, almost every ensures
    verifies with no step. The work is the invariants of two loops. Victim is W1 plus R4's early
    return for Free frames; FlushAll is W2 plus "pt and clock stay". Fetch is code: hit, then
    Victim, Evict and Load, each a new Pool value.
H2. Victim: six invariants: the range of v, "no Free frame passed" (R4), the -1 sentinel
    (R3), fs[v] Unpinned, least lastUse so far (R1), strictly least before v (R2). Fetch: Evict
    must drop the evicted pid from pt and write a dirty page back; Load adds pid to pt and
    advances the clock; a hit advances it too. FlushAll: Inv and View as invariants (R6), and
    the cleaned prefix plus the untouched rest (R5).
H3. Victim:   invariant forall k :: 0 <= k < i ==> fs[k].Holds?
              invariant v >= 0 ==> forall k :: 0 <= k < v && Unpinned(fs[k]) ==> fs[v].lastUse < fs[k].lastUse
              body: if fs[i].Free? { return i; }
                    if Unpinned(fs[i]) && (v == -1 || fs[i].lastUse < fs[v].lastUse) { v := i; }
    Evict:    if f.Free? then p else Pool(WriteBack(p.disk, f), p.frames[i := Free], p.pt - {f.pid}, p.clock)
    FlushAll: invariant forall k :: 0 <= k < j ==> p'.frames[k] == Clean(p.frames[k])
              invariant forall k :: j <= k < |p.frames| ==> p'.frames[k] == p.frames[k]
*/
