// M197 | Write-back simulates write-through | 12-18 min | simulation relation, map Keys, quantifier over a subset type, induction over a run, generalizing a lemma, memory hierarchy
// GOAL
//   Two cache designs over 16 word-sized addresses (Addr: an int in 0..15). Each machine has its
//   OWN memory, a map that holds every address (Full(m)), and its own cache, a partial map from
//   Addr with at most CAP = 4 lines. Both take the same labelled operations Op: Read(a) and
//   Write(a, v) on a hit, Fill(a) when a is absent and there is room, and Evict(a), with the victim
//   named in the label. Enabled(keys, op) says when op may run (keys: the cached addresses). No
//   timing, no crashes. The WRITE-BACK machine WB(mem, cache) keeps a Line(v, dirty) per cached
//   address: Write updates the line and marks it dirty, and only evicting a dirty line writes it to
//   memory. The WRITE-THROUGH machine WT(mem, cache) writes cache and memory on every Write.
//   NextWB/NextWT give the next state and OutWB/OutWT what a step returns (Some(value) for a Read,
//   None otherwise). A run applies a sequence of operations ops in order: RunsWB(s, ops) says each
//   op is enabled where it runs, and OutsWB(s, ops) is the sequence of values returned (RunsWT and
//   OutsWT likewise).
//   1. Write Rel(s, t), the simulation relation (which WB state s matches which WT state t), so
//      that the frozen lemmas verify with their EMPTY bodies: InitRel (equal full memories and
//      empty caches are related) and Sim (from related states, an op enabled on WB is enabled on
//      WT, both steps return the same value, and the next states are related).
//   2. Prove WBRunsLikeWT: from the same memory m and empty caches, every run of WB is a run of WT
//      that returns the same values. Its induction needs a helper lemma of your own.
//
// GUIDE
//   Entries R1–R4, W1–W2: one per construct, each an experiment (toggle its step, see the error
//   it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Rel and WBRunsLikeWT below each have a SKELETON: the order in which those entries are used.

// BEGIN SPEC
const N: int := 16
const CAP: int := 4
type Addr = a: int | 0 <= a < N

datatype Option<T> = None | Some(val: T)
datatype Line = Line(v: int, dirty: bool)
datatype Op = Read(a: Addr) | Write(a: Addr, v: int) | Fill(a: Addr) | Evict(a: Addr)

// Each machine has its own memory (every address) and its own cache (the cached addresses).
datatype WB = WB(mem: map<Addr, int>, cache: map<Addr, Line>)
datatype WT = WT(mem: map<Addr, int>, cache: map<Addr, int>)

ghost predicate Full(m: map<Addr, int>)
{
  forall a: Addr :: a in m
}

// Read, Write and Evict need a hit; Fill needs a miss and a free line.
ghost predicate Enabled(keys: set<Addr>, op: Op)
{
  match op
  case Read(a) => a in keys
  case Write(a, _) => a in keys
  case Fill(a) => a !in keys && |keys| < CAP
  case Evict(a) => a in keys
}

// Write marks the line dirty; Fill loads a clean line; Evict writes back only a dirty line.
ghost function NextWB(s: WB, op: Op): (s': WB)
  requires Full(s.mem) && Enabled(s.cache.Keys, op)
  ensures Full(s'.mem)
{
  match op
  case Read(a) => s
  case Write(a, v) => s.(cache := s.cache[a := Line(v, true)])
  case Fill(a) => s.(cache := s.cache[a := Line(s.mem[a], false)])
  case Evict(a) =>
    if s.cache[a].dirty then WB(s.mem[a := s.cache[a].v], s.cache - {a})
    else s.(cache := s.cache - {a})
}

ghost function OutWB(s: WB, op: Op): Option<int>
  requires Enabled(s.cache.Keys, op)
{
  if op.Read? then Some(s.cache[op.a].v) else None
}

// Write goes to the cache AND to memory; Evict just drops the line.
ghost function NextWT(t: WT, op: Op): (t': WT)
  requires Full(t.mem) && Enabled(t.cache.Keys, op)
  ensures Full(t'.mem)
{
  match op
  case Read(a) => t
  case Write(a, v) => WT(t.mem[a := v], t.cache[a := v])
  case Fill(a) => t.(cache := t.cache[a := t.mem[a]])
  case Evict(a) => t.(cache := t.cache - {a})
}

ghost function OutWT(t: WT, op: Op): Option<int>
  requires Enabled(t.cache.Keys, op)
{
  if op.Read? then Some(t.cache[op.a]) else None
}

// A run applies ops in order. RunsWB: every op is enabled where it runs. OutsWB: what each returns.
ghost predicate RunsWB(s: WB, ops: seq<Op>)
  requires Full(s.mem)
  decreases |ops|
{
  ops == [] || (Enabled(s.cache.Keys, ops[0]) && RunsWB(NextWB(s, ops[0]), ops[1..]))
}

ghost function OutsWB(s: WB, ops: seq<Op>): seq<Option<int>>
  requires Full(s.mem) && RunsWB(s, ops)
  decreases |ops|
{
  if ops == [] then [] else [OutWB(s, ops[0])] + OutsWB(NextWB(s, ops[0]), ops[1..])
}

ghost predicate RunsWT(t: WT, ops: seq<Op>)
  requires Full(t.mem)
  decreases |ops|
{
  ops == [] || (Enabled(t.cache.Keys, ops[0]) && RunsWT(NextWT(t, ops[0]), ops[1..]))
}

ghost function OutsWT(t: WT, ops: seq<Op>): seq<Option<int>>
  requires Full(t.mem) && RunsWT(t, ops)
  decreases |ops|
{
  if ops == [] then [] else [OutWT(t, ops[0])] + OutsWT(NextWT(t, ops[0]), ops[1..])
}
// END SPEC

/* SKELETON · Rel
  Rel is a list of conjuncts, && one per line. Its requires makes s.mem[a] and t.mem[a] safe for
  every a: Addr. The frozen lemmas have empty bodies: they verify only if Rel says enough.
  1. The two caches hold the same addresses (an equality of the two key sets). It moves Enabled
     from WB to WT, and it makes a lookup t.cache[a] safe wherever a in s.cache is known, so it
     goes first.                                                                               R1
  2. Cached values agree: a forall over the cached addresses, WB line value = WT value. This
     gives Sim's equal outputs.                                                                R1
  3. Memories agree where nothing is cached: a forall over Addr (write the type), guarded by
     a !in s.cache. A Fill copies each machine's own memory into its cache, so step 2 needs it.
                                                                                           R3, W1
  4. Two conjuncts that no output mentions, there only so that Sim keeps step 3, as R2's backup.
     Ask what Evict does: afterwards the address is uncached, and step 3 compares the two
     memories there. What does each memory hold for it?
       one about WB alone, for the lines that are not dirty               forall a :: … ==> …
       one about WT alone, for every cached address                       forall a :: … ==> …
                                                                                           R2
  Checkpoints. Rel = true (the stub): five errors, "a postcondition could not be proved on this
  return path": four at Sim's Enabled(t.cache.Keys, op) (related locations: the Write, Fill and
  Evict cases of Enabled, Fill twice), one at OutWB(s, op) == OutWT(t, op). Steps 1–2 only: one
  error, at Sim's Rel(NextWB(s, op), NextWT(t, op)) (related location: your step 2 line). Steps
  1–3 only: the same error, related location your step 3 line. Without just one of step 4's
  conjuncts: the same error. Without step 1: six errors, the first "element might not be in
  domain" at t.cache[a] in your step 2 line, then the stub's four Enabled errors and
  Rel(NextWB(s, op), NextWT(t, op)). Step 3 with forall a instead of forall a: Addr: one error,
  "element might not be in domain" on that line.
  Try a checkpoint on a copy: tools/check-file <copy>.
*/

// BEGIN SPEC
ghost predicate Rel(s: WB, t: WT)
  requires Full(s.mem) && Full(t.mem)
// END SPEC
{
  && s.cache.Keys == t.cache.Keys
  && (forall a :: a in s.cache ==> s.cache[a].v == t.cache[a])
  && (forall a: Addr :: a !in s.cache ==> s.mem[a] == t.mem[a])
  // WHY: evicting a clean line leaves WB memory alone, so it must already hold the value.
  && (forall a :: a in s.cache && !s.cache[a].dirty ==> s.cache[a].v == s.mem[a])
  // WHY: the write-through invariant; without it, evicting a dirty line breaks the line above.
  && (forall a :: a in t.cache ==> t.cache[a] == t.mem[a])
}

// BEGIN SPEC
lemma InitRel(m: map<Addr, int>)
  requires Full(m)
  ensures Rel(WB(m, map[]), WT(m, map[]))
{
}

lemma Sim(s: WB, t: WT, op: Op)
  requires Full(s.mem) && Full(t.mem) && Rel(s, t)
  requires Enabled(s.cache.Keys, op)
  ensures Enabled(t.cache.Keys, op)
  ensures Rel(NextWB(s, op), NextWT(t, op))
  ensures OutWB(s, op) == OutWT(t, op)
{
}
// END SPEC

/* SKELETON · WBRunsLikeWT
  1. An induction on ops straight from the start states fails: after the first op the caches are
     no longer empty, so a hypothesis about empty caches says nothing there. Write a helper lemma
     for EVERY related pair, above WBRunsLikeWT:
       lemma {:induction false} SimRun(s: WB, t: WT, ops: seq<Op>)
     requires: both memories full, Rel(s, t), RunsWB(s, ops); ensures: what WBRunsLikeWT ensures,
     with s and t in place of the start states; decreases |ops| (the default measure starts with
     s, and a step does not make s smaller).                                                   R4
  2. Its body: if ops != [], call Sim(s, t, ops[0]) (its ensures give Rel at the next states,
     which the recursive call requires), then SimRun on the next states and ops[1..].           R4
  3. WBRunsLikeWT: one call of SimRun at WB(m, map[]) and WT(m, map[]). The verifier finds Rel
     there by itself (that is InitRel's statement); calling InitRel(m) first does no harm.     W2
  Checkpoints. Without decreases |ops|: "cannot prove termination; try supplying a decreases
  clause" at the recursive call. Without the recursive call: two errors, "a postcondition could
  not be proved on this return path" at SimRun's ensures (one with a related location in RunsWT's
  body). Without the Sim call: SimRun still verifies once Rel is complete, because the verifier
  reads Rel's body; with the stub Rel = true it gives four "function precondition could not be
  proved" errors at the recursive call and one at SimRun's ensures. With the call, SimRun
  verifies even while Rel is still the stub, so Rel and SimRun can be done in either order.
  The empty WBRunsLikeWT: two errors at its ensures, as for the missing recursive call.
  Without {:induction false} (and with decreases |ops|), Dafny's own induction proves SimRun
  with an empty body: still a solution, but the general statement is then all you wrote.
*/
// The induction runs over every related pair, not only the start states.
lemma {:induction false} SimRun(s: WB, t: WT, ops: seq<Op>)
  requires Full(s.mem) && Full(t.mem) && Rel(s, t) && RunsWB(s, ops)
  ensures RunsWT(t, ops) && OutsWB(s, ops) == OutsWT(t, ops)
  decreases |ops|
{
  if ops != [] {
    // WHY: Sim gives the recursive call's Rel without SimRun reading Rel's body.
    Sim(s, t, ops[0]);
    SimRun(NextWB(s, ops[0]), NextWT(t, ops[0]), ops[1..]);
  }
}

// BEGIN SPEC
lemma WBRunsLikeWT(m: map<Addr, int>, ops: seq<Op>)
  requires Full(m) && RunsWB(WB(m, map[]), ops)
  ensures RunsWT(WT(m, map[]), ops) && OutsWB(WB(m, map[]), ops) == OutsWT(WT(m, map[]), ops)
// END SPEC
{
  SimRun(WB(m, map[]), WT(m, map[]), ops);
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Rel starts with what Sim's Enabled and outputs ask for: same keys, same cached values (R1).
    Then follow the failing step: a Fill copies memory into the cache, so the memories must agree
    where nothing is cached (R3, W1); an Evict then exposes an address in memory again, so add
    what keeps that line, like R2's backup. WBRunsLikeWT is W2: a general lemma (R4), called once.
H2. Evicting a clean WB line leaves WB memory alone, while WT memory at that address holds the
    last value written there: so a clean WB line must equal WB memory, and every WT line must
    equal WT memory (the write-through invariant). A shorter relation also works: same keys, same
    cached values, and t.mem[a] equal to what the CPU sees through WB at every a: Addr (the dirty
    line's value, else s.mem[a]). The helper SimRun is WBRunsLikeWT for any related s, t.
H3. Rel: && s.cache.Keys == t.cache.Keys
         && (forall a :: a in s.cache ==> s.cache[a].v == t.cache[a])
         && (forall a: Addr :: a !in s.cache ==> s.mem[a] == t.mem[a])
         && (forall a :: a in s.cache && !s.cache[a].dirty ==> s.cache[a].v == s.mem[a])
         && (forall a :: a in t.cache ==> t.cache[a] == t.mem[a])
    lemma {:induction false} SimRun(s: WB, t: WT, ops: seq<Op>)
      requires Full(s.mem) && Full(t.mem) && Rel(s, t) && RunsWB(s, ops)
      ensures RunsWT(t, ops) && OutsWB(s, ops) == OutsWT(t, ops)
      decreases |ops|
*/
