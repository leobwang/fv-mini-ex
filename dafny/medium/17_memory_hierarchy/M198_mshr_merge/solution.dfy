// M198 | Non-blocking cache MSHRs | 12-18 min | ghost field, data invariant, map comprehension, map key removal, multiset, memory hierarchy
// GOAL
//   A non-blocking cache keeps taking requests while misses are outstanding. Each outstanding
//   miss is held in an MSHR (miss status holding register): one per missing line, at most
//   MSHRS = 4. Addresses are Addr (an int in 0..15) and lines are word-sized, so a line is one
//   address. The backing memory mem is read-only and holds every address (Full(mem)). Request ids
//   are ints. The state NB(mshr, memQ, resp, lineOf): mshr maps each missing line to the ids
//   waiting for it, in arrival order; memQ is the multiset (E053) of lines requested from
//   memory, one copy per request, so a second request for a line is a second copy; resp maps
//   each answered id to the value returned; the ghost field lineOf records the line each id asked
//   for (specs read it, compiled code may not). Waiting(s, id): id waits in some MSHR.
//   Waiters(s, a): the ids waiting on line a. Safe(mem, s), the safety property: exactly one
//   memory request per MSHR and none for other lines (memQ == multiset(mshr.Keys), so no line
//   has two outstanding fetches), at most MSHRS entries, no id waits in two entries, no id is
//   both waiting and answered, and every answer is mem at the line its id asked for. Memory may
//   return lines in any order. Simplifications: no timing; an MSHR holds any number of waiting ids (real ones
//   have a few target slots and stall when those are full); the cache array itself is not
//   modelled, so FillReturn installs nothing and a later request for that line misses again.
//   1. Write Inv(mem, s), an invariant that implies Safe, so that the frozen lemmas verify with
//      their EMPTY bodies: InitInv (the empty state satisfies Inv) and InvSafe (Inv implies Safe).
//   2. Write Miss (request id misses on line a: merge into a's MSHR, a secondary miss; or
//      allocate an MSHR and request a from memory; or stall when all four hold other lines) and
//      FillReturn (memory returns line a: answer every id waiting on a with mem[a], free the
//      MSHR). Their ensures pin the new state; each must also keep Inv. Both methods carry
//      {:isolate_assertions}: each assertion, each line of Inv(mem, s') included, is checked on
//      its own. Checked together, those lines can run out of resources even when all are true.
//
// GUIDE
//   Entries R1–R5, W1–W2: one per construct, each an experiment (toggle its step, see the error
//   it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Inv, Miss and FillReturn below each have a SKELETON: the order in which those entries are used.

// BEGIN SPEC
const N: int := 16
const MSHRS: int := 4
type Addr = a: int | 0 <= a < N

ghost predicate Full(m: map<Addr, int>)
{
  forall a: Addr :: a in m
}

// mshr: missing line -> waiting ids (arrival order); memQ: one copy per memory request;
// resp: answered id -> value; lineOf (ghost): the line each id asked for.
datatype NB = NB(mshr: map<Addr, seq<int>>, memQ: multiset<Addr>, resp: map<int, int>,
                 ghost lineOf: map<int, Addr>)

ghost predicate Waiting(s: NB, id: int)
{
  exists l :: l in s.mshr && id in s.mshr[l]
}

ghost function Waiters(s: NB, a: Addr): seq<int>
{
  if a in s.mshr then s.mshr[a] else []
}

ghost predicate Safe(mem: map<Addr, int>, s: NB)
  requires Full(mem)
{
  && s.memQ == multiset(s.mshr.Keys)
  && |s.mshr| <= MSHRS
  && (forall l1, l2, id :: l1 in s.mshr && l2 in s.mshr && id in s.mshr[l1] && id in s.mshr[l2] ==> l1 == l2)
  && (forall l, id :: l in s.mshr && id in s.mshr[l] ==> id !in s.resp)
  && (forall id :: id in s.resp ==> id in s.lineOf && s.resp[id] == mem[s.lineOf[id]])
}
// END SPEC

/* SKELETON · Inv
  Inv is a list of conjuncts, && one per line. Its requires makes mem[a] safe for every a: Addr.
  InitInv and InvSafe are frozen with EMPTY bodies, and Miss and FillReturn assume Inv(mem, s)
  and must give Inv(mem, s'): so Inv must imply Safe and survive both methods. Two lines.
  1. Safe(mem, s) itself (a ghost predicate (E046) may call another). InvSafe needs all of it,
     and the methods use its lines: memQ == multiset(mshr.Keys) makes s.mshr[a] safe in
     FillReturn, and the size bound is what makes a stall mean "all four busy".
  2. One line about the ghost record lineOf that Safe does not state. Find it from the failing
     step: with step 1 alone, FillReturn fails on Safe's last line. Ask what FillReturn writes
     into resp for an id waiting on line a, and what Safe's last line compares that value with.
     Shape: forall l, id :: l in s.mshr && id in s.mshr[l] ==> … (no types on the binders: l
     is used as a key of s.mshr and id as an element of s.mshr[l], so Dafny infers both). R1
  Checkpoints (with Miss and FillReturn written). Inv = true: seven errors. Five "a
  postcondition could not be proved on this return path" at InvSafe's ensures Safe(mem, s), one
  per line of Safe (related location: that line); one in Miss at its ensures !accepted <==> …;
  one "element might not be in domain" at s.mshr[a] in FillReturn. Step 2 without step 1: the
  same seven. Step 1 only: one error, at FillReturn's ensures Inv(mem, s') (related locations:
  your step 1 line, then Safe's last line, the one about resp).
  Try a checkpoint on a copy: tools/check-file <copy>.
*/

// BEGIN SPEC
ghost predicate Inv(mem: map<Addr, int>, s: NB)
  requires Full(mem)
// END SPEC
{
  && Safe(mem, s)
  && (forall l, id :: l in s.mshr && id in s.mshr[l] ==> id in s.lineOf && s.lineOf[id] == l)
}

// BEGIN SPEC
lemma InitInv(mem: map<Addr, int>)
  requires Full(mem)
  ensures Inv(mem, NB(map[], multiset{}, map[], map[]))
{
}

lemma InvSafe(mem: map<Addr, int>, s: NB)
  requires Full(mem) && Inv(mem, s)
  ensures Safe(mem, s)
{
}
// END SPEC

/* SKELETON · Miss
  One if / else if / else, in the order of the ensures. Every branch assigns s' and accepted.
  1. a in s.mshr, a secondary miss: append id to a's waiting ids; memQ stays as it is (a is
     already requested; a second copy of a would be a second fetch). accepted := true.    R3
  2. Otherwise, if |s.mshr| < MSHRS (a free MSHR): a new entry a ↦ [id], and one copy of a
     joins memQ (memQ + multiset{a}). accepted := true. Safe's size bound holds with one more
     key, and memQ == multiset(mshr.Keys) still holds because both sides gained one a.    R3
  3. Otherwise stall: s' := s and accepted := false. Here Inv's bound gives |s.mshr| == MSHRS.
  4. In both accepting branches, record the id's line in the ghost field too: one datatype
     update sets two fields, s.(mshr := …, lineOf := …), or build NB(…) with all four. The
     requires id !in s.resp && !Waiting(s, id) says id is not answered and waits nowhere yet:
     so adding it to a's MSHR keeps Safe's "no id waits in two entries" and "no id is waiting
     and answered" lines for id itself, and lineOf[id := a] overwrites no recorded line of a
     waiting id.                                                              R1, R2, R4, W1
  Checkpoints. Step 4 missing (lineOf left as it was, in either accepting branch): two errors,
  both "a postcondition could not be proved on this return path": one at ensures Inv(mem, s')
  (related location: your Inv's lineOf line), one at ensures accepted ==> … s'.lineOf == ….
  Step 2 tested with |s.mshr| <= MSHRS: one error, at ensures Inv(mem, s') (related locations:
  your Inv's Safe(mem, s) line, then Safe's line |s.mshr| <= MSHRS). A secondary miss that also
  adds a copy of a to memQ: the same error, ending at Safe's memQ line.
  Try a checkpoint on a copy: tools/check-file <copy>.
*/

// BEGIN SPEC
method {:isolate_assertions} Miss(mem: map<Addr, int>, s: NB, id: int, a: Addr) returns (s': NB, accepted: bool)
  requires Full(mem) && Inv(mem, s)
  requires id !in s.resp && !Waiting(s, id)    // a fresh id: not answered, not waiting
  ensures Inv(mem, s')
  ensures !accepted <==> a !in s.mshr && |s.mshr| == MSHRS   // stall only when all MSHRs are busy
  ensures !accepted ==> s' == s
  ensures accepted ==> s'.resp == s.resp && s'.lineOf == s.lineOf[id := a]
  // secondary miss: merge, no new memory request
  ensures accepted && a in s.mshr ==> s'.mshr == s.mshr[a := s.mshr[a] + [id]] && s'.memQ == s.memQ
  // primary miss: a new MSHR, and a is requested from memory
  ensures accepted && a !in s.mshr ==> s'.mshr == s.mshr[a := [id]] && s'.memQ == s.memQ + multiset{a}
// END SPEC
{
  if a in s.mshr {
    s' := s.(mshr := s.mshr[a := s.mshr[a] + [id]], lineOf := s.lineOf[id := a]);
    accepted := true;
  } else if |s.mshr| < MSHRS {
    s' := NB(s.mshr[a := [id]], s.memQ + multiset{a}, s.resp, s.lineOf[id := a]);
    accepted := true;
  } else {
    s', accepted := s, false;
  }
}

/* SKELETON · FillReturn
  1. The waiting ids: var ids := s.mshr[a]; it is safe because a in s.memQ and your Inv gives
     memQ == multiset(mshr.Keys).                                                         R3
  2. One assignment builds the new state: mshr loses the key a (m - {a}), memQ loses one copy
     of a (multiset difference memQ - multiset{a}), resp gets every id in ids with value mem[a]
     (a map comprehension over the sequence ids, joined to s.resp with +), and lineOf
     stays.                                                                           R5, W2
  Checkpoints. memQ left as it was: one error, "a postcondition could not be proved on this
  return path" at ensures Inv(mem, s') (related locations: your Inv's Safe(mem, s) line, then
  Safe's line s.memQ == multiset(s.mshr.Keys)).
  The two maps joined in the other order, (map …) + s.resp, verifies too: no waiting id is in
  resp (Safe), so they share no key.
  Try a checkpoint on a copy: tools/check-file <copy>.
*/

// BEGIN SPEC
method {:isolate_assertions} FillReturn(mem: map<Addr, int>, s: NB, a: Addr) returns (s': NB)
  requires Full(mem) && Inv(mem, s)
  requires a in s.memQ                          // memory answers a pending request
  ensures Inv(mem, s')
  ensures s'.mshr == s.mshr - {a} && s'.memQ == s.memQ - multiset{a} && s'.lineOf == s.lineOf
  ensures forall id :: id in s'.resp <==> id in s.resp || id in Waiters(s, a)
  ensures forall id :: id in s'.resp ==> s'.resp[id] == if id in Waiters(s, a) then mem[a] else s.resp[id]
// END SPEC
{
  var ids := s.mshr[a];
  s' := NB(s.mshr - {a}, s.memQ - multiset{a}, s.resp + map id | id in ids :: mem[a], s.lineOf);
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Inv starts with Safe, for InvSafe. Then follow the failing step: FillReturn hands every id
    waiting on a the value mem[a], and Safe compares it with mem at lineOf of that id (R1). Miss
    is three branches in the order of its ensures, and its accepting branches update the ghost
    field as well (R2, W1). FillReturn is one assignment (R3, R5, W2).
H2. The missing line: every waiting id's recorded line is the line it waits on. Miss records
    lineOf[id := a]; id !in s.resp and !Waiting(s, id) say id is new: it ends up in one entry
    only, is not answered, and its old lineOf entry belongs to no waiting id (R4).
    FillReturn: var ids := s.mshr[a]; then resp is s.resp + a map comprehension over ids.
H3. Inv:  && Safe(mem, s)
          && (forall l, id :: l in s.mshr && id in s.mshr[l] ==> id in s.lineOf && s.lineOf[id] == l)
    Miss, merge branch: s' := s.(mshr := s.mshr[a := s.mshr[a] + [id]], lineOf := s.lineOf[id := a]);
    FillReturn: s' := NB(s.mshr - {a}, s.memQ - multiset{a}, s.resp + map id | id in ids :: mem[a], s.lineOf);
*/
