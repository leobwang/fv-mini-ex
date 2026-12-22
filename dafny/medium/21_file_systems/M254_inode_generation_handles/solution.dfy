// M254 | Inode generations and stale handles | 12-18 min | class invariant, ghost field, ghost set, array initializer, search loop, existential invariant, decreases, file systems
// GOAL
//   An inode table with NI = 8 slots, numbered by Ino (a nat). used[i] says inode i is allocated, and
//   gen[i] is slot i's generation number. A file handle Handle(ino, gen) is what an NFS (Network File
//   System) server gives a client in place of a path. Live(h) says the handle still reaches a file:
//   its slot is in use and the slot's generation equals the handle's. The ghost field Issued is the
//   set of every handle Alloc has ever returned. The safety property: when an inode is freed and its
//   number reused, an old handle must never reach the new file (NFS answers it with "stale file
//   handle"). So Free(i) kills exactly the handles of slot i. Alloc returns a handle that was never
//   issued before, makes exactly that handle live, and so never brings back a dead issued handle.
//   Write the body of Valid(), the invariant the constructor establishes and Free and Alloc keep, and
//   the bodies of the constructor, Free and Alloc. Alloc finds a free slot with one while loop.
//   Client is frozen: it shows the guarantee (free a slot, allocate it again, and the first handle is
//   no longer live). `const` fields are set once, in the constructor.
//
// GUIDE
//   Entries R1–R5, W1–W2: one per construct, each an experiment (toggle its step, see the error
//   it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each hole below has a SKELETON: the order in which those entries are used.

/* SKELETON · Valid
  Valid is the class invariant: the constructor must make it true, and Free and Alloc assume
  it on entry and must make it true again. Its frozen ensures names two conjuncts it must
  contain; the third is yours to design.
  1. The shape: both arrays have NI cells (the frozen ensures asks for exactly this).        W1
  2. One conjunct ties the ghost set Issued to the arrays, as R2 ties tickets to a counter
     and W1 ties readings to per-sensor peaks: for every issued handle h,                R2, W1
       its slot is a real slot, h.ino < NI (write it first: it keeps used[h.ino] and
       gen[h.ino] in range), and
       its generation is bounded by its slot's current generation gen[h.ino].
     How tight that bound must be depends on whether the slot is in use. Alloc will return
     (i, gen[i]) for a free slot i, and that handle must be new: so while a slot is FREE, no
     issued handle of it may carry gen[i]. A slot IN USE has given out (i, gen[i]) itself.
     Write the two cases with if used[h.ino] then … else ….
  Checkpoints (try them on a copy of the solution: tools/check-file <copy>). With Valid still
  `true`: "a postcondition could not be proved on this return path" twice on Valid's ensures
  (used.Length == NI, gen.Length == NI), and once on Alloc's h !in old(Issued). Without
  h.ino < NI: "index out of range" on used[h.ino]. The same bound <= for both cases: the
  postcondition error on Alloc's h !in old(Issued). The strict bound < for both cases: the
  postcondition error on Alloc's Valid(), with the related location Valid's forall.
*/

// BEGIN SPEC
type Ino = nat
const NI: nat := 8

datatype Handle = Handle(ino: Ino, gen: nat)

class InodeTable {
  const used: array<bool>
  const gen: array<nat>
  ghost var Issued: set<Handle>

  ghost predicate Valid()
    reads this, used, gen
    ensures Valid() ==> used.Length == NI && gen.Length == NI
// END SPEC
  {
    used.Length == NI && gen.Length == NI &&
    forall h: Handle :: h in Issued ==>
      h.ino < NI && (if used[h.ino] then h.gen <= gen[h.ino] else h.gen < gen[h.ino])
  }

/* SKELETON · Live is frozen; the hole is the constructor (InodeTable)
  1. Make the two arrays, NI cells each. Every slot starts free, so used needs an
     initializer; gen may start at anything.                                                 R3
  2. Nothing has been issued: Issued := {}.                                                  R1
  Valid then holds with no assert (there is no issued handle to check), and so do the fresh
  clauses.
  Checkpoints. used := new bool[NI] with no initializer: "a postcondition could not be proved
  on this return path", on forall i: Ino :: i < NI ==> !used[i]. Without step 2: that error
  twice, on Valid() (related location: Valid's forall) and on Issued == {}.
*/

// BEGIN SPEC
  predicate Live(h: Handle)
    reads this, used, gen
  {
    h.ino < used.Length && h.ino < gen.Length && used[h.ino] && gen[h.ino] == h.gen
  }

  constructor ()
    ensures Valid() && Issued == {} && fresh(used) && fresh(gen)
    ensures forall i: Ino :: i < NI ==> !used[i]
// END SPEC
  {
    used := new bool[NI](_ => false);
    gen := new nat[NI];
    Issued := {};
  }

/* SKELETON · Free
  1. Mark the slot free: used[i] := false.
  2. Change the slot's generation so that Valid holds again: while slot i was in use its
     issued handles were bounded by gen[i], and a free slot needs the strict bound. One
     assignment to gen[i].                                                                   R2
  The two other ensures (Issued unchanged; exactly the handles of slot i stop being live)
  need no assert: one array cell changes in each array.
  Checkpoints. Without step 2: "a postcondition could not be proved on this return path", on
  Valid() (related location: Valid's forall). Without step 1: the same error on !used[i], and
  only that one: after a failed ensures the verifier assumes it for the rest of the path, and
  !used[i] contradicts the unchanged used[i], so the Live clause is not reported.
*/

// BEGIN SPEC
  method Free(i: Ino)
    requires Valid() && i < NI && used[i]
    modifies this, used, gen
    ensures Valid() && Issued == old(Issued) && !used[i]
    ensures forall g: Handle :: Live(g) <==> old(Live(g)) && g.ino != i
// END SPEC
  {
    used[i] := false;
    gen[i] := gen[i] + 1;
  }

/* SKELETON · Alloc
  1. Find a free slot: i := 0, then one loop, while used[i] { i := i + 1; }.
     The guard is not a comparison, so Dafny guesses no measure: give it one.                R4
     Nothing in the guard keeps used[i] in range either. The invariant that does says "a
     free slot is still ahead of i": the requires gives it at i = 0, and a pass that skips
     a used slot keeps it.                                                                   R5
  2. Take the slot (used[i] := true) and return its handle at the current generation,
     h := Handle(i, gen[i]).
  3. Record the handle in the ghost set.                                                     R1
  No assert: Valid says no issued handle of the free slot i carries gen[i], so h is new, and
  the other ensures follow from that (only h became live, so no dead handle came back).
  Checkpoints. Without the measure: "cannot prove termination; try supplying a decreases
  clause for the loop" on the while. Without the invariant: "index out of range" on used[i]
  in the guard. Without step 3: "a postcondition could not be proved on this return path" on
  Issued == old(Issued) + {h}. Without used[i] := true: the same error on Valid() (related
  location: Valid's forall), since the slot is still free and h carries gen[i]. It is the only
  error: Valid, assumed after it fails, contradicts the state, so the later ensures go unreported.
*/

// BEGIN SPEC
  method Alloc() returns (h: Handle)
    requires Valid() && exists i: Ino :: i < NI && !used[i]
    modifies this, used, gen
    ensures Valid() && Live(h) && h !in old(Issued) && Issued == old(Issued) + {h}
    ensures forall g: Handle :: g in old(Issued) && !old(Live(g)) ==> !Live(g)
    ensures forall g: Handle :: Live(g) <==> old(Live(g)) || g == h
// END SPEC
  {
    var i: Ino := 0;
    while used[i]
      invariant exists k: Ino :: i <= k < NI && !used[k]
      decreases NI - i
    {
      i := i + 1;
    }
    used[i] := true;
    h := Handle(i, gen[i]);
    Issued := Issued + {h};
  }
}

// BEGIN SPEC
method Client()
{
  var t := new InodeTable();
  assert !t.used[0];
  var h1 := t.Alloc();
  t.Free(h1.ino);
  var h2 := t.Alloc();
  assert t.Live(h2) && !t.Live(h1);
}
// END SPEC

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Valid ties Issued to the arrays, slot by slot (W1's shape), and it is what makes Alloc's
    handle new (R2's argument, once per slot). Free changes gen[i] so the freed slot's old handles
    fall strictly below it. Alloc's loop is R5's search with R4's measure.
H2. Valid: the two lengths, then for every h in Issued: h.ino < NI, and h.gen <= gen[h.ino] if
    used[h.ino], h.gen < gen[h.ino] if not. Constructor: used all false (R3), Issued empty. Free:
    used[i] := false and gen[i] := gen[i] + 1. Alloc: loop to a free slot (R4, R5), set used[i],
    h := Handle(i, gen[i]), add h to Issued (R1).
H3. used.Length == NI && gen.Length == NI && forall h: Handle :: h in Issued ==>
      h.ino < NI && (if used[h.ino] then h.gen <= gen[h.ino] else h.gen < gen[h.ino])
    used := new bool[NI](_ => false); gen := new nat[NI]; Issued := {};
    while used[i] invariant exists k: Ino :: i <= k < NI && !used[k] decreases NI - i
*/
