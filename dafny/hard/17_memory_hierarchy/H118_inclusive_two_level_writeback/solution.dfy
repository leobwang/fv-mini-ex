// H118 | Inclusive two-level write-back hierarchy | 60-100 min | two-level abstraction function, inclusion invariant, back-invalidation, stutter steps, frame condition, compiled :| over map keys, map cardinality, method contracts, milestones, memory hierarchy
// GOAL
//   A two-level cache hierarchy over 16 word-sized addresses (Addr: an int in 0..15). mem is a
//   map that holds every address (Full(mem)). L1, the small cache next to the CPU, holds at most
//   CAP1 = 2 lines; L2, the bigger cache between L1 and memory, at most CAP = 4. Each cache is a
//   partial map from Addr to Line(v, dirty): v is the cached value, and dirty means v is newer
//   than the level below and has not been written back yet. Both caches are WRITE-BACK (a write
//   hit changes only the L1 line and marks it dirty; memory changes only when a line leaves L2)
//   and WRITE-ALLOCATE (a write miss first brings the address into the caches). The hierarchy is
//   INCLUSIVE: every address in L1 is also in L2.
//   Shape(s) is: mem is full, both capacities hold, and inclusion. View(s) is what the CPU sees:
//   Dirty(c) is the dirty values of cache c, Overlay(m, d) is m with d's values on top, and View
//   is L1's dirty values over L2's dirty values over mem. A VICTIM is a line removed to make
//   room. An L1 victim that is dirty is written into its L2 line. An L2 victim x must leave L1 as
//   well (BACK-INVALIDATION, which keeps inclusion), and the newest dirty value of x (L1's if
//   that line is dirty, else L2's) is written back to mem. The CPU does not see evictions: they
//   leave View unchanged (stutter steps). No timing, no crashes.
//   1. Write Valid(s), the invariant, as the body of the frozen predicate. InitValid (frozen,
//      empty body) says that memory with two empty caches satisfies it.
//   2. Write Read(s, a) and Write(s, a, v). Both keep Shape and Valid. Read returns View(s)[a]
//      and leaves View unchanged; Write changes View at a only, to v. Afterwards a is in L1. A
//      hit (a already in L1) changes nothing else. On a miss, a new L2 line is clean and holds
//      memory's value (Read's new L1 line is clean too), and the state changes only as
//      MissFrame(s, s', a) allows: L2 loses at most one line (its victim); L1 loses at most one
//      line too, unless an L2 victim was also in L1 (back-invalidated); a line that stays keeps
//      its value, except that an L2 line takes the dirty line of an L1 victim at its address;
//      memory changes only at an address that left L2. MissFrame bounds the victims but does
//      not demand a full level first: an extra eviction is allowed (the CPU cannot see it).
//   The four MILESTONEs (EvictL1, EvictL2, Fill, Bring) are optional helpers for step 2.
//
// GUIDE
//   Entries R1–R6, W1–W2: one per construct, each an experiment (toggle its step, see the error
//   it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Valid, Read and Write below each have a SKELETON: the order in which those entries are used.

// BEGIN SPEC
const N: int := 16
const CAP1: int := 2
const CAP: int := 4
type Addr = a: int | 0 <= a < N

datatype Line = Line(v: int, dirty: bool)

// mem: every address. l1, l2: the cached addresses of each level.
datatype Hier = Hier(mem: map<Addr, int>, l1: map<Addr, Line>, l2: map<Addr, Line>)

ghost predicate Full(m: map<Addr, int>)
{
  forall a: Addr :: a in m
}

// Memory is full, the capacities hold, and the hierarchy is inclusive.
ghost predicate Shape(s: Hier)
{
  && Full(s.mem)
  && |s.l1| <= CAP1
  && |s.l2| <= CAP
  && s.l1.Keys <= s.l2.Keys
}

ghost function Dirty(c: map<Addr, Line>): map<Addr, int>
{
  map x | x in c && c[x].dirty :: c[x].v
}

ghost function Overlay(mem: map<Addr, int>, dirty: map<Addr, int>): map<Addr, int> {
  map x: Addr | x in mem :: if x in dirty then dirty[x] else mem[x]
}

// What the CPU sees: L1's dirty values over L2's dirty values over memory.
ghost function View(s: Hier): map<Addr, int>
{
  Overlay(Overlay(s.mem, Dirty(s.l2)), Dirty(s.l1))
}

// What a miss on a may do (s before, s' after). Each level gains at most a. L2 is no smaller, so
// it loses at most one line (its victim). L1 is no smaller either, unless one of its addresses
// left L2 (back-invalidation). A line that stays in L1 is unchanged. A line that stays in L2 is
// unchanged, except that it takes the dirty line of an L1 victim at its address. Memory changes
// only at an address that left L2 (a write-back).
ghost predicate MissFrame(s: Hier, s': Hier, a: Addr)
{
  && s'.l1.Keys <= s.l1.Keys + {a}
  && s'.l2.Keys <= s.l2.Keys + {a}
  && |s'.l2| >= |s.l2|
  && (|s'.l1| >= |s.l1| || !(s.l1.Keys <= s'.l2.Keys))
  && (forall x :: x in s.l1 && x in s'.l1 ==> s'.l1[x] == s.l1[x])
  && (forall x :: x in s.l2 && x in s'.l2 ==>
        s'.l2[x] == if x in s.l1 && x !in s'.l1 && s.l1[x].dirty then s.l1[x] else s.l2[x])
  && (forall x :: x in s.mem && (x !in s.l2 || x in s'.l2) ==> x in s'.mem && s'.mem[x] == s.mem[x])
}
// END SPEC

/* SKELETON · Valid
  Valid is a list of conjuncts, && one per line. Its requires gives Shape(s): s.mem[a] is safe
  for every a: Addr, and inclusion makes s.l2[a] safe wherever a in s.l1 is known. View reads
  only DIRTY lines, so a clean line is invisible to it: dropping a clean line never changes View
  (R2's probe). Valid is needed only where a clean line's VALUE is used. Find those places in
  Read and in a miss first.
  1. One conjunct per level, about that level's clean lines (M197 had one, for its one cache).
     For each, decide what the clean value must equal for its uses to be right. Test your answer
     by hand: write a, evict a from L1 only, read a again. Now L1's line is clean, L2's is
     dirty, and memory is old. Both binders are guarded by a key of a cache, so they need no
     type.                                                                              R1, R2
  Checkpoints (with the milestones, Read and Write solved). Valid = true (the stub): two errors,
  "a postcondition could not be proved on this return path": at Fill's body (related location
  its ensures a in s'.l1 && s'.l1[a] == Line(View(s)[a], false)) and at the return of Read's hit
  (related location ensures v == View(s)[a]). Without the L1 conjunct only: one error, the one
  at Read's return. Without the L2 conjunct only: the same two errors as the stub. An L1
  conjunct that compares with memory: two errors, at Fill's body (related location its
  ensures Shape(s') && Valid(s'), at your L1 conjunct) and at the return of Read's hit.
  Valid = false: InitValid fails ("a postcondition could not be proved").
  Try a checkpoint on a copy: tools/check-file <copy>.
*/

// BEGIN SPEC
ghost predicate Valid(s: Hier)
  requires Shape(s)
// END SPEC
{
  // WHY: a hit returns a clean L1 line's value, so it must be what View shows (L2's line).
  && (forall a :: a in s.l1 && !s.l1[a].dirty ==> s.l1[a].v == s.l2[a].v)
  // WHY: Fill copies a clean L2 value into L1, so it must be memory's.
  && (forall a :: a in s.l2 && !s.l2[a].dirty ==> s.l2[a].v == s.mem[a])
}

// BEGIN SPEC
lemma InitValid(m: map<Addr, int>)
  requires Full(m)
  ensures Shape(Hier(m, map[], map[])) && Valid(Hier(m, map[], map[]))
{
}
// END SPEC

/* SKELETON · Read
  Read is short once four helpers exist: the MILESTONEs below. Each milestone function is ONE
  expression (an if-then-else of new Hier values, or s.(f := e)); its ensures then verify with
  no step, because View is a map comprehension compared key by key (R3). Bring is a method.
  1. EvictL1(s, x): the GOAL's L1 victim. Ask which value View shows at x before and after, for
     a clean and for a dirty line (W1, with L2 in the place of the base).                R3, W1
  2. EvictL2(s, x): the GOAL's back-invalidation. x may have a line in one level or in both, each
     clean or dirty: go through the cases, and make mem[x] end as what View showed.       R3, W1
  3. Fill(s, a), a not in L1: install clean lines. Which level holds the value View shows at a,
     when a is in L2 and when it is not?                                                     R2
  4. Bring(s, a), a method, a not in L1: make room, then Fill. Fill's two requires say which
     levels need room, and when. An L2 victim must not be a: choose the test so that it cannot
     be. Either level may go first. Its ensures are ALL that Read and Write learn about its
     result (R6): its last line, MissFrame(s, s', a), is what their MissFrame ensures need.
     Inside Bring the frame needs no step: the milestones are functions, and the verifier sees
     their bodies.                                                              R4, R5, R6, W2
  5. Read: a hit changes nothing; a miss is Bring's work.                                    R6
  Checkpoints (each "a postcondition could not be proved on this return path" with the related
  location named, unless quoted otherwise).
  - EvictL1 that drops a dirty line without copying it: "Verification out of resource (EvictL1)",
    here because the body is wrong (a correct body can run out too: see the inline checkpoint
    below), and the same for Bring, which calls it.
  - EvictL2 that always writes back L2's line (no merge of a dirty L1 value): ensures
    View(s') == View(s).
  - EvictL2 that leaves x in L1: ensures Shape(s') && Valid(s'), with "this proposition could not
    be proved" at Shape's s.l1.Keys <= s.l2.Keys.
  - Fill that copies mem[a] into L1 when a is in L2: ensures Shape(s') && Valid(s'), at your L1
    conjunct.
  - Bring without the L1 room step: "function precondition could not be proved" at the Fill call
    (related location Fill's requires … && |s.l1| < CAP1); without the L2 room step: the same,
    related location requires a in s.l2 || |s.l2| < CAP.
  - The L1 victim picked without the test |s'.l1| == CAP1 around it: "cannot establish the
    existence of LHS values that satisfy the such-that predicate" at var y :| y in s'.l1;.
  - L2 room made whenever L2 is full, even if a is in L2 (the victim may be a): "Verification out
    of resource (Bring)".
  - EvictL1's body written inline in Bring instead of the call: "Verification out of resource
    (Bring)", although the body is correct.
  - Read without the hit case: "a precondition for this call could not be proved" at the Bring
    call (related location Bring's requires … && a !in s.l1).
  - Bring without its ensures MissFrame(s, s', a): three errors at Read's
    ensures a !in s.l1 ==> MissFrame(s, s', a), with "this proposition could not be proved" at
    each of MissFrame's first three lines (the two about keys and |s'.l2| >= |s.l2|), and
    "Verification out of resource (Write)".
  "Verification out of resource" names no clause. To get one, write {:isolate_assertions} on that
  declaration in a copy (method {:isolate_assertions} Read(…), function {:isolate_assertions}
  EvictL1(…)): each goal is then checked by itself, and the message points at the goal that
  fails. For the EvictL1 checkpoint above that is ensures View(s') == View(s); for the L2
  victim that may be a, ensures MissFrame(s, s', a); the correct inline body verifies.
  Try a checkpoint on a copy: tools/check-file <copy>.
*/

// MILESTONE (optional: change or delete)
function EvictL1(s: Hier, x: Addr): (s': Hier)
  requires Shape(s) && Valid(s) && x in s.l1
  ensures Shape(s') && Valid(s')
  ensures View(s') == View(s)
  ensures s'.l1 == s.l1 - {x} && s'.l2.Keys == s.l2.Keys && s'.mem == s.mem
{
  if s.l1[x].dirty then Hier(s.mem, s.l1 - {x}, s.l2[x := s.l1[x]])
  else s.(l1 := s.l1 - {x})
}

// MILESTONE (optional: change or delete)
function EvictL2(s: Hier, x: Addr): (s': Hier)
  requires Shape(s) && Valid(s) && x in s.l2
  ensures Shape(s') && Valid(s')
  ensures View(s') == View(s)
  ensures s'.l1 == s.l1 - {x} && s'.l2 == s.l2 - {x}
  ensures forall y: Addr :: y != x ==> s'.mem[y] == s.mem[y]
{
  // WHY: a dirty L1 copy is newer than L2's line, so it is the one memory must get.
  var ln := if x in s.l1 && s.l1[x].dirty then s.l1[x] else s.l2[x];
  var m := if ln.dirty then s.mem[x := ln.v] else s.mem;
  Hier(m, s.l1 - {x}, s.l2 - {x})
}

// MILESTONE (optional: change or delete)
function Fill(s: Hier, a: Addr): (s': Hier)
  requires Shape(s) && Valid(s) && a !in s.l1 && |s.l1| < CAP1
  requires a in s.l2 || |s.l2| < CAP
  ensures Shape(s') && Valid(s')
  ensures View(s') == View(s)
  ensures a in s'.l1 && s'.l1[a] == Line(View(s)[a], false)
  ensures a in s.l2 ==> s'.l2 == s.l2
  ensures a !in s.l2 ==> a in s'.l2 && s'.l2[a] == Line(s.mem[a], false)
  ensures s'.mem == s.mem
{
  if a in s.l2 then s.(l1 := s.l1[a := Line(s.l2[a].v, false)])
  else Hier(s.mem, s.l1[a := Line(s.mem[a], false)], s.l2[a := Line(s.mem[a], false)])
}

// MILESTONE (optional: change or delete)
method Bring(s: Hier, a: Addr) returns (s': Hier)
  requires Shape(s) && Valid(s) && a !in s.l1
  ensures Shape(s') && Valid(s')
  ensures View(s') == View(s)
  ensures a in s'.l1 && s'.l1[a] == Line(View(s)[a], false)
  ensures a !in s.l2 ==> a in s'.l2 && s'.l2[a] == Line(s.mem[a], false)
  ensures MissFrame(s, s', a)
{
  s' := s;
  if |s'.l1| == CAP1 {
    var y :| y in s'.l1;
    s' := EvictL1(s', y);
  }
  // WHY: only a miss in L2 needs room there; the victim is then never a.
  if a !in s'.l2 && |s'.l2| == CAP {
    var x :| x in s'.l2;
    s' := EvictL2(s', x);
  }
  s' := Fill(s', a);
}

// BEGIN SPEC
method Read(s: Hier, a: Addr) returns (s': Hier, v: int)
  requires Shape(s) && Valid(s)
  ensures Shape(s') && Valid(s')
  ensures v == View(s)[a]
  ensures View(s') == View(s)
  ensures a in s'.l1 && s'.l1[a].v == v
  ensures a in s.l1 ==> s' == s
  ensures a !in s.l1 ==> !s'.l1[a].dirty
  ensures a !in s.l2 ==> a in s'.l2 && s'.l2[a] == Line(v, false)
  ensures a !in s.l1 ==> MissFrame(s, s', a)
// END SPEC
{
  if a in s.l1 {
    return s, s.l1[a].v;
  }
  s' := Bring(s, a);
  v := s'.l1[a].v;
}

/* SKELETON · Write
  1. A hit (a in s.l1): write-back, so only one line of one level changes.
  2. A miss: write-allocate, so first get to a state in which a hit's update is right.   R6, W2
  Checkpoints. A miss without Bring (only the L1 update): "a postcondition could not be proved
  on this return path" at ensures Shape(s') && Valid(s'), with "this proposition could not be
  proved" at Shape's |s.l1| <= CAP1 and at s.l1.Keys <= s.l2.Keys (two errors). Line(v, false)
  instead of Line(v, true) after Bring: "Verification out of resource (Write)", here because
  the body is wrong. The same for a write-through on a miss (mem[a := v] after Bring): MissFrame
  lets memory change only at an address that left L2. With {:isolate_assertions} on Write (see
  Read's checkpoints) the message for Line(v, false) points at ensures Shape(s') && Valid(s')
  and at ensures a in s'.l1 && s'.l1[a] == Line(v, true).
  Try a checkpoint on a copy: tools/check-file <copy>.
*/

// BEGIN SPEC
method Write(s: Hier, a: Addr, v: int) returns (s': Hier)
  requires Shape(s) && Valid(s)
  ensures Shape(s') && Valid(s')
  ensures View(s') == View(s)[a := v]
  ensures a in s'.l1 && s'.l1[a] == Line(v, true)
  ensures a in s.l1 ==> s' == s.(l1 := s.l1[a := Line(v, true)])
  ensures a !in s.l2 ==> a in s'.l2 && s'.l2[a] == Line(View(s)[a], false)
  ensures a !in s.l1 ==> MissFrame(s, s', a)
// END SPEC
{
  if a in s.l1 {
    return s.(l1 := s.l1[a := Line(v, true)]);
  }
  s' := Bring(s, a);
  s' := s'.(l1 := s'.l1[a := Line(v, true)]);
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. View ignores clean lines, so Valid is only about clean lines: one conjunct per level, each
    comparing a clean line with the level below (R1, R2). Each milestone function is one
    expression, and its ensures then verify with no step (R3, W1). Bring is W2 twice, L1 first,
    then L2 (R4, R5); Read and Write are a hit case and a call of Bring (R6).
H2. A clean L1 line holds the value of its L2 line; a clean L2 line holds memory's value.
    EvictL2 writes back L1's value when L1's copy of x is dirty (it is newer than L2's), else
    L2's value when that line is dirty; both levels lose x. Bring:
      if |s'.l1| == CAP1 { var y :| y in s'.l1; s' := EvictL1(s', y); }
    then the same for L2, guarded by a !in s'.l2 && |s'.l2| == CAP, then s' := Fill(s', a);.
H3. Valid: && (forall a :: a in s.l1 && !s.l1[a].dirty ==> s.l1[a].v == s.l2[a].v)
           && (forall a :: a in s.l2 && !s.l2[a].dirty ==> s.l2[a].v == s.mem[a])
    EvictL2: var ln := if x in s.l1 && s.l1[x].dirty then s.l1[x] else s.l2[x];
             var m := if ln.dirty then s.mem[x := ln.v] else s.mem;
             Hier(m, s.l1 - {x}, s.l2 - {x})
*/
