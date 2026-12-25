// M123 | MSI coherence: single writer, many readers | 12-18 min | inductive invariant, invariant strengthening, ghost history variable, enum datatype, witness for a forall, case split on an operation, computer architecture
// GOAL
//   Three caches (Cache = 0, 1, 2) share one memory word over an atomic snooping bus: one bus
//   transaction per step, no transient states. Cache c is in state st[c]: I (invalid: no copy),
//   S (shared: a read-only copy) or M (modified: the only copy, possibly newer than memory), and
//   holds data[c] (meaningless in I). mem is memory's value. last is a ghost field: the hardware
//   has no such register, only the proof sees it. It is the value of the most recent store.
//   Load(s, c) returns the new state and the value read: a hit (S or M) reads data[c]; a miss (I)
//   issues GetS: the M owner, if any (Owner(st) is its index, -1 when there is none), writes its
//   data back to memory and drops to S, then c gets memory's value in S. Store(s, c, v) issues
//   GetM: every other cache goes to I, c goes to M with data v, and last := v (a store writes the
//   whole word, so nothing is fetched). Evict(s, c): an M copy is written back, then c goes to I.
//   Next(s, op) is one step: a load, store or evict by any cache. Safety is SWMR (single writer,
//   many readers): if some cache is M, every other cache is I.
//   Write Inv, the inductive invariant (it may assume WF(s): both sequences have 3 entries).
//   Frozen lemmas with empty bodies test it: InitInv (Init ==> Inv; data is arbitrary in Init),
//   InvSafe (Inv ==> SWMR) and LoadSeesLast (under Inv, every load returns last). Then prove
//   InvStep: Inv before any Next step ==> Inv after it. Inv and InvStep may not call Owner
//   (BANNED): state Inv with quantifiers over Cache, as you would for any number of caches.
// BANNED: Owner
//
// GUIDE
//   Entries R1–R4, W1: one per construct, each an experiment (toggle its step, see the error it
//   fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The predicate Inv and the lemma InvStep each have a SKELETON: the order in which those entries
//   are used.

// BEGIN SPEC
const N := 3
type Cache = c: int | 0 <= c < N

datatype MSI = I | S | M

datatype Sys = Sys(st: seq<MSI>, data: seq<int>, mem: int, ghost last: int)

ghost predicate WF(s: Sys)
{
  |s.st| == N && |s.data| == N
}

ghost predicate Init(s: Sys)
{
  && WF(s)
  && (forall c: Cache :: s.st[c] == I)
  && s.mem == s.last
}

function Owner(st: seq<MSI>): int
  requires |st| == N
{
  if st[0] == M then 0 else if st[1] == M then 1 else if st[2] == M then 2 else -1
}

ghost function Load(s: Sys, c: Cache): (Sys, int)
  requires WF(s)
{
  if s.st[c] != I then (s, s.data[c])
  else
    var o := Owner(s.st);
    var st := if o >= 0 then s.st[o := S] else s.st;
    var mem := if o >= 0 then s.data[o] else s.mem;
    (s.(st := st[c := S], data := s.data[c := mem], mem := mem), mem)
}

ghost function Store(s: Sys, c: Cache, v: int): Sys
  requires WF(s)
{
  s.(st := [I, I, I][c := M], data := s.data[c := v], last := v)
}

ghost function Evict(s: Sys, c: Cache): Sys
  requires WF(s)
{
  if s.st[c] == M then s.(st := s.st[c := I], mem := s.data[c])
  else s.(st := s.st[c := I])
}

datatype Op = LoadOp(c: Cache) | StoreOp(c: Cache, v: int) | EvictOp(c: Cache)

ghost function Next(s: Sys, op: Op): Sys
  requires WF(s)
{
  match op
  case LoadOp(c) => Load(s, c).0
  case StoreOp(c, v) => Store(s, c, v)
  case EvictOp(c) => Evict(s, c)
}

ghost predicate SWMR(s: Sys)
  requires WF(s)
{
  forall i: Cache, j: Cache :: i != j && s.st[i] == M ==> s.st[j] == I
}
// END SPEC

/* SKELETON · Inv
  1. Inv may index s.st[c] and s.data[c] for any c: Cache, because its requires gives WF(s).
     Write one conjunct per line, each starting with &&: an error then points at one line. R1, R3
  2. InvSafe needs SWMR: make SWMR(s) the first conjunct. SWMR alone is already inductive
     (InvStep goes through), but it says nothing about values, so LoadSeesLast fails.         R2
  3. Say where the value last can be found. A load reads one of two places: the copy data[c]
     of a cache that is not I (a hit), or memory, possibly just refreshed by the owner's
     write-back (a miss). For each place, ask in which states it holds last and write that as
     a conjunct over the ghost field. In R2 every copy agrees with memory and memory with
     last; here a store writes only the storing cache, so memory can fall behind. Decide when.   R2, R3
  4. Run the file. If InvStep fails, the related location names the conjunct that a step broke;
     it may need another conjunct to hold it up (R3), or a guard that says when it is true.     R3
  Checkpoints. Inv still true: two errors, "a postcondition could not be proved on this return
  path", at ensures SWMR(s) of InvSafe and at ensures Load(s, c).1 == s.last of LoadSeesLast.
  Inv = SWMR(s) alone: only the second. SWMR plus a conjunct about the copies but none about
  memory: the LoadSeesLast error, and an InvStep error whose related location is the copies
  conjunct. A memory conjunct that claims s.mem == s.last in every state: an InvStep error whose
  related location is that line.
*/

// BEGIN SPEC
ghost predicate Inv(s: Sys)
  requires WF(s)
// END SPEC
{
  && SWMR(s)
  && (forall c: Cache :: s.st[c] != I ==> s.data[c] == s.last)
  && ((forall c: Cache :: s.st[c] != M) ==> s.mem == s.last)
}

// BEGIN SPEC
lemma InitInv(s: Sys)
  requires Init(s)
  ensures Inv(s)
{}

lemma InvSafe(s: Sys)
  requires WF(s) && Inv(s)
  ensures SWMR(s)
{}

lemma LoadSeesLast(s: Sys, c: Cache)
  requires WF(s) && Inv(s)
  ensures Load(s, c).1 == s.last
{}
// END SPEC

/* SKELETON · InvStep
  1. Next is a match over op, and the verifier unfolds Next, Load, Store and Evict by itself:
     with a good Inv, most cases need no help. Case on op (match, or if op.StoreOp?) only to
     put a line where it is needed; W1 shows the shape.                                       W1
  2. A conjunct whose left side is a forall over caches (no cache is in some state ==> …) is
     the one to watch: after a step that puts some cache c in that state, the verifier must see
     that the forall is now false, and it never looks at Next(s, op).st[c] unless that term
     appears. Assert the fact about cache c in the new state.                                  R4
  Checkpoints. With the solution's Inv and an empty body: one error, "a postcondition could not be
  proved on this return path", at ensures Inv(Next(s, op)), with the related location on the
  conjunct about memory. Try your own body on a copy with tools/check-file <copy>.
*/

// BEGIN SPEC
lemma InvStep(s: Sys, op: Op)
  requires WF(s) && Inv(s)
  ensures Inv(Next(s, op))
// END SPEC
{
  if op.StoreOp? {
    // WHY: cache op.c is now M, which makes "no cache is M" false; the verifier never looks at
    // that cache's new state unless this term appears.
    assert Next(s, op).st[op.c] == M;
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. SWMR is inductive but too weak (R2): add what a load needs. Two places hold data, the
    copies and memory; for each, when does it hold last? (R2, R3)
H2. Two conjuncts to add, one per place that a load reads. The copies: in which of the states M, S
    and I does data[c] hold last? Memory: a store leaves it behind, so it holds last only under a
    condition on all three caches, and in one direction only (while the condition fails, memory
    may still equal last by chance). In InvStep, only the store case needs a line: the new M cache
    is the witness that the condition is false (R4).
H3. The memory conjunct: && ((forall c: Cache :: s.st[c] != M) ==> s.mem == s.last)
    After a store by op.c its left side is false. Which term about Next(s, op) shows that?
*/
