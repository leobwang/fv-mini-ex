// M124 | MESI without a ghost history | 12-18 min | refinement mapping, inductive invariant, two-binder forall, seq comprehension, function precondition, silent transitions, computer architecture
// GOAL
//   Three caches keep copies of one memory word under the MESI protocol, on an atomic snooping
//   bus (one step is one whole bus transaction; no transient states). Cache c (c: Cache, an int
//   in 0..2) is in state st[c]: M (modified: it has stored to the word since memory last saw it),
//   E (exclusive: the only cached copy), S (shared: one of possibly several copies) or I (invalid:
//   no copy); data[c] is its copy and mem the memory word. The frozen steps Load, Store, Downgrade
//   and Evict say in their comments what they do; a store in M or E is silent (no bus traffic).
//   There is NO ghost history variable: no field records the value last stored. Write Abs(s),
//   the value a load would return now, computed from the state alone (an abstraction function,
//   or refinement mapping), and Inv(s), an inductive invariant. The frozen tests have empty
//   bodies and must then verify: InitOk, LoadOk (a load returns Abs(s), and Abs is unchanged),
//   StoreOk (afterwards Abs is v), DowngradeOk and EvictOk (Abs unchanged), each also keeping
//   Inv, and Safe (a cache in M or E is the only holder). InitOk pins Abs against constants,
//   StoreOk against "Abs is just mem".
//
// GUIDE
//   Entries R1–R5, W1: one per construct, each an experiment (toggle its step, see the error it
//   fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Inv and Abs below each have a SKELETON: the order in which those entries are used.

// BEGIN SPEC
datatype MESI = M | E | S | I

type Cache = c: int | 0 <= c < 3

// st[c] is cache c's state and data[c] its copy (meaningless in I); mem is the memory word.
datatype Sys = Sys(st: seq<MESI>, data: seq<int>, mem: int)

ghost predicate WF(s: Sys)
{
  |s.st| == 3 && |s.data| == 3
}

function Init(v: int): Sys
{
  Sys([I, I, I], [0, 0, 0], v)
}

// No cache other than c holds the line.
predicate Alone(s: Sys, c: Cache)
  requires WF(s)
{
  forall d: Cache :: d != c ==> s.st[d] == I
}

// Hit: return c's copy, change nothing. Miss (I): a bus read, allowed once no cache is in M.
// c is filled from memory, in E if no other cache holds the line, else in S; an E copy drops to S.
function Load(s: Sys, c: Cache): (Sys, int)
  requires WF(s)
  requires s.st[c] == I ==> forall d: Cache :: s.st[d] != M
{
  if s.st[c] != I then (s, s.data[c])
  else
    var st' := seq(3, d requires 0 <= d < 3 =>
                 if d == c then (if Alone(s, c) then E else S)
                 else if s.st[d] == E then S else s.st[d]);
    (s.(st := st', data := s.data[c := s.mem]), s.mem)
}

// In M or E: silent (no bus traffic). In S or I: a bus read-exclusive invalidates every other
// cache (a copy in M elsewhere is dropped unwritten: c overwrites the whole word).
function Store(s: Sys, c: Cache, v: int): Sys
  requires WF(s)
{
  if s.st[c] == M || s.st[c] == E then s.(st := s.st[c := M], data := s.data[c := v])
  else s.(st := seq(3, d requires 0 <= d < 3 => if d == c then M else I), data := s.data[c := v])
}

// A cache in M answers a snoop: it writes its copy back and drops to S.
function Downgrade(s: Sys, c: Cache): Sys
  requires WF(s) && s.st[c] == M
{
  s.(st := s.st[c := S], mem := s.data[c])
}

// Eviction: M writes back; E and S drop silently.
function Evict(s: Sys, c: Cache): Sys
  requires WF(s)
{
  if s.st[c] == M then s.(st := s.st[c := I], mem := s.data[c]) else s.(st := s.st[c := I])
}
// END SPEC

/* SKELETON · Inv
  1. Sizes first: WF(s). Every test applies Load, Store or Abs (which require WF) and indexes
     s.st[c] in its requires; they are well-formed only if Inv(s) gives WF(s). Later clauses
     may then index, since each conjunct is checked assuming the ones above it.               R2
  2. An exclusivity clause, a two-binder forall over caches: a cache in some states is the
     only holder. Which states? Find the steps that change one cache and touch no other (the
     silent ones), and read Safe.                                                             R3
  3. A data clause, a forall over caches: which copies must equal mem? Those a hit can return
     while Abs is mem, and those another cache's step can turn into such a state without
     refreshing them. Follow every way a cache can enter each state, including Load's
     broadcast.                                                                               R1, R4, W1
  Checkpoints (with Abs written). Inv still true: 19 errors, "index out of range" and "function
  precondition could not be proved" in the tests' requires and ensures, plus postconditions:
  step 1 removes all but the postconditions. WF(s) after a clause that indexes: two errors,
  "index out of range", in that clause. Step 1 alone: five errors, "a postcondition could not
  be proved on this return path", at Load(s, c).1 == Abs(s), Abs(Store(s, c, v)) == v,
  Abs(Downgrade(s, c)) == Abs(s), Abs(Evict(s, c)) == Abs(s) and Safe's s.st[d] == I. With
  the other clauses as in H3: an exclusivity clause for M alone gives two errors, at
  Inv(Store(s, c, v)) (related location: your exclusivity clause) and at Safe's ensures; a data
  clause for S alone gives two errors in LoadOk, at Inv(Load(s, c).0) (related location: your
  data clause) and at Load(s, c).1 == Abs(s).
  Try a checkpoint on a copy: tools/check-file <copy>.
*/

// BEGIN SPEC
ghost predicate Inv(s: Sys)
// END SPEC
{
  && WF(s)
  && (forall c: Cache, d: Cache :: c != d && (s.st[c] == M || s.st[c] == E) ==> s.st[d] == I)
  // WHY: E needs it too: a hit in E returns data[c], and another cache's Load turns E into S.
  && (forall c: Cache :: s.st[c] == S || s.st[c] == E ==> s.data[c] == s.mem)
}

/* SKELETON · Abs
  1. Abs reads the current state only, like R5's Total: no history, just st, data and mem.
     Ask where the newest value can be when memory does not have it. Which step writes a value
     without touching mem, and which steps copy a value into mem?                            R5
  2. Three caches: an if-then-else chain over st[0], st[1], st[2], with a last case for when
     no cache has that value. Under your Inv, at most one branch can apply.                  R5, R3
  Checkpoints (with Inv written). Abs = s.mem: four errors, "a postcondition could not be proved
  on this return path", at Load(s, c).1 == Abs(s), Abs(Store(s, c, v)) == v, Abs(Downgrade(s,
  c)) == Abs(s) and Abs(Evict(s, c)) == Abs(s). Abs = s.data[0]: three errors, at
  Abs(Init(v)) == v, Load(s, c).1 == Abs(s) and Abs(Store(s, c, v)) == v. Abs written with
  `var c: Cache :| …`: one error, at Abs(Store(s, c, v)) == v (see Traps).
*/

// BEGIN SPEC
ghost function Abs(s: Sys): int
  requires WF(s)
// END SPEC
{
  if s.st[0] == M then s.data[0]
  else if s.st[1] == M then s.data[1]
  else if s.st[2] == M then s.data[2]
  else s.mem
}

// BEGIN SPEC
lemma InitOk(v: int)
  ensures Inv(Init(v))
  ensures Abs(Init(v)) == v
{
}

lemma LoadOk(s: Sys, c: Cache)
  requires Inv(s)
  requires s.st[c] == I ==> forall d: Cache :: s.st[d] != M
  ensures Inv(Load(s, c).0)
  ensures Load(s, c).1 == Abs(s)
  ensures Abs(Load(s, c).0) == Abs(s)
{
}

lemma StoreOk(s: Sys, c: Cache, v: int)
  requires Inv(s)
  ensures Inv(Store(s, c, v))
  ensures Abs(Store(s, c, v)) == v
{
}

lemma DowngradeOk(s: Sys, c: Cache)
  requires Inv(s) && s.st[c] == M
  ensures Inv(Downgrade(s, c))
  ensures Abs(Downgrade(s, c)) == Abs(s)
{
}

lemma EvictOk(s: Sys, c: Cache)
  requires Inv(s)
  ensures Inv(Evict(s, c))
  ensures Abs(Evict(s, c)) == Abs(s)
{
}

lemma Safe(s: Sys, c: Cache, d: Cache)
  requires Inv(s) && c != d && (s.st[c] == M || s.st[c] == E)
  ensures s.st[d] == I
{
}
// END SPEC

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Inv has three parts: sizes (R2), who may hold alongside whom (R3), and which copies equal
    memory (R1, as W1's WInv). Abs is W1's WAbs with one more case: where the value lives when
    memory is stale (R5).
H2. A store writes data[c] and leaves mem behind, in state M; Downgrade and Evict copy data[c]
    from an M cache to mem. So Abs is the M cache's copy if there is one, else mem. A hit in E
    returns data[c], and another cache's load turns E into S, so an E copy must equal mem just
    as an S copy does; a silent E-to-M store works only if E, like M, means "no other holder".
    (Evicting an E or S copy never changes Abs: it needs no clause.)
H3. Inv:  && WF(s)
          && (forall c: Cache, d: Cache :: c != d && (s.st[c] == M || s.st[c] == E) ==> s.st[d] == I)
          && (forall c: Cache :: s.st[c] == S || s.st[c] == E ==> s.data[c] == s.mem)
    Abs:  H2's rule, written as the chain of SKELETON · Abs step 2.
*/
