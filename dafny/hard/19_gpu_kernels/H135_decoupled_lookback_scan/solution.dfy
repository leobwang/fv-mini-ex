// H135 | Decoupled look-back single-pass scan | 45-90 min | state machine, inductive invariant design, datatype match, discriminators, assign-such-that, sequence extensionality, behavior induction, forall statement, milestones, CUB decoupled look-back, GPU scan
// GOAL
//   CUB's single-pass prefix scan (Merrill and Garland, "decoupled look-back"). The input is cut
//   into G tiles, one per thread block b (0 <= b < G, G >= 1), and agg[b] is the sum of tile b,
//   which block b computes first (agg is fixed; G = |agg|). Sum(s) = s[0] + ... + s[|s| - 1], so
//   block b's inclusive prefix is Sum(agg[..b + 1]). Each block publishes a status flag:
//   Invalid (nothing yet), Aggregate(v) (v is its own tile sum) or Prefix(v) (v is its inclusive
//   prefix). Its program counter pc[b] is Idle, Looking(j, acc) (it is reading the flag of block
//   j and has added up acc so far) or Done. Init: every flag Invalid, every block Idle. Start(b):
//   block 0 publishes Prefix(agg[0]) and is Done; any other block publishes Aggregate(agg[b])
//   and starts looking back at block b - 1 with acc = 0. Look(b): a looking block reads the
//   CURRENT flag of block j. Invalid: it spins (the state is unchanged). Aggregate(v): it adds v
//   and moves on to block j - 1. Prefix(v): it publishes Prefix(acc + v + agg[b]) and is Done.
//   Next is one Start or Look step of any block, so the blocks interleave arbitrarily. As
//   everywhere in this topic a step is atomic: CUB packs a flag and its value into one word, so
//   a read sees a whole flag. Safe: every published Prefix(v) at block j has
//   v == Sum(agg[..j + 1]). A behavior tr (a seq of states) has IsBehavior(agg, tr): Init at
//   tr[0] and Next between neighbours. Prove BehaviorSafe: every state of every behavior is
//   safe. Safe is not inductive: you design the inductive invariant Inv (the main hole) and
//   prove the three obligations InitInv, InvStep and InvSafe, given as milestones with empty
//   bodies, like SumSnoc and InvAt. CUDA
//   subset: only the flag words; CUB looks back over a warp-wide window of 32 predecessors at a
//   time, the model one at a time. Safety only: nothing claims that a spinning block finishes.
//
// GUIDE
//   Entries R1–R4, W1: one per construct, each an experiment (toggle its step, see the error it
//   fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each declaration below with a hole has a SKELETON: the order in which those entries are used.

// BEGIN SPEC
// Sum(s) = s[0] + ... + s[|s| - 1]; it peels off the LAST element.
function Sum(s: seq<int>): int { if |s| == 0 then 0 else Sum(s[..|s| - 1]) + s[|s| - 1] }

// A tile's status flag (CUB: SCAN_TILE_INVALID, SCAN_TILE_PARTIAL, SCAN_TILE_INCLUSIVE).
datatype Status = Invalid | Aggregate(v: int) | Prefix(v: int)

// Where a block is in its look-back.
datatype PC = Idle | Looking(j: int, acc: int) | Done

datatype State = State(status: seq<Status>, pc: seq<PC>)

ghost predicate WF(agg: seq<int>, s: State)
{
  && |agg| >= 1
  && |s.status| == |agg|
  && |s.pc| == |agg|
}

ghost predicate Init(agg: seq<int>, s: State)
{
  && WF(agg, s)
  && (forall b :: 0 <= b < |agg| ==> s.status[b] == Invalid && s.pc[b] == Idle)
}

// CUB AgentScan::ConsumeTile with TilePrefixCallbackOp (decoupled look-back), block b = tile_idx,
// agg[b] = tile_aggregate:
//   if (tile_idx == 0) {
//     tile_state.SetInclusive(0, tile_aggregate);              -> Start(0): Prefix(agg[0]), Done
//   } else {
//     tile_state.SetPartial(tile_idx, tile_aggregate);         -> Start(b): Aggregate(agg[b])
//     predecessor = tile_idx - 1; exclusive = 0;               ->   Looking(b - 1, 0)
//     do {
//       tile_state.WaitForValid(predecessor, status, value);   -> Look(b) on Invalid: spin
//       exclusive += value; predecessor -= 1;                  -> Look(b) on Aggregate(v)
//     } while (status != SCAN_TILE_INCLUSIVE);
//     tile_state.SetInclusive(tile_idx, exclusive + tile_aggregate);  -> Look(b) on Prefix(v)
//   }
ghost predicate Start(agg: seq<int>, s: State, s': State, b: int)
{
  && WF(agg, s)
  && 0 <= b < |agg|
  && s.pc[b] == Idle
  && s' == (if b == 0
            then State(s.status[0 := Prefix(agg[0])], s.pc[0 := Done])
            else State(s.status[b := Aggregate(agg[b])], s.pc[b := Looking(b - 1, 0)]))
}

ghost predicate Look(agg: seq<int>, s: State, s': State, b: int)
{
  && WF(agg, s)
  && 0 <= b < |agg|
  && s.pc[b].Looking?
  && 0 <= s.pc[b].j < |agg|
  && s' == (match s.status[s.pc[b].j]
              case Invalid => s
              case Aggregate(v) => s.(pc := s.pc[b := Looking(s.pc[b].j - 1, s.pc[b].acc + v)])
              case Prefix(v) => State(s.status[b := Prefix(s.pc[b].acc + v + agg[b])], s.pc[b := Done]))
}

ghost predicate Next(agg: seq<int>, s: State, s': State)
{
  exists b: int :: Start(agg, s, s', b) || Look(agg, s, s', b)
}

ghost predicate Safe(agg: seq<int>, s: State)
{
  && WF(agg, s)
  && forall j :: 0 <= j < |agg| && s.status[j].Prefix? ==> s.status[j].v == Sum(agg[..j + 1])
}

ghost predicate IsBehavior(agg: seq<int>, tr: seq<State>)
{
  && |tr| >= 1
  && Init(agg, tr[0])
  && forall k :: 0 <= k < |tr| - 1 ==> Next(agg, tr[k], tr[k + 1])
}
// END SPEC

/* SKELETON · Inv
  Inv is yours. Write one conjunct per line, with a comment naming its role, so that an error's
  related location points at the one that fails. Find the conjuncts by counterexamples to
  induction (R1): start from WF and Safe's own fact, run InvStep, and read each error's related
  location. It names a conjunct that some step breaks from a state your Inv allows but no run
  reaches. Ask which step, and what fact about the old state rules that state out; add it, and
  repeat. The solution has these roles (the formulas are yours; H3 gives the subtle one):
    1. the lengths (WF);
    2. an Aggregate flag carries its own block's tile sum;
    3. a Prefix flag carries its block's inclusive prefix (Safe's fact);
    4. a looking block (pc[b] is Looking): its predecessor index j stays in a range that keeps
       every slice in this conjunct valid (an upper bound of b or of |agg| both verify), and
       acc is the sum of the tile sums of the blocks strictly between j and b. Sum only gives
       prefixes, so write that window as the difference of two Sum prefixes.              R1, W1
  No step for Init and Safe: with roles 1-4, InitInv and InvSafe need no body. And no role for
  "only block b writes status[b]": Next's updates say it, and the verifier reads them.
  Checkpoints, with every other body from the solution (try each on a copy of this file with
  `tools/check-file <copy>`; an error is "a postcondition could not be proved on this return
  path" unless quoted otherwise). Inv := true (the stub): four errors in InvSafe (related
  locations: the three lengths in WF, and the forall in Safe). The first guess Inv := Safe(agg,
  s): one error in InvStep, at the if line (related location: the forall in Safe). Without
  role 4: one error in InvStep (related location: role 3). Without role 2: one error in InvStep
  (related location: role 4). Role 4 without the range of j: "upper bound below lower bound or
  above length of sequence" at the slice in your Inv. With a lower bound of 0 on j: one error
  in InvStep (related location: role 4). Ask which Look moves j below 0 from a state your Inv
  allows. Two fixes verify: a bound that allows that j, or a fact in role 2 that rules the
  read out.
*/

ghost predicate Inv(agg: seq<int>, s: State)
{
  // role 1: the lengths
  && WF(agg, s)
  // role 2: an Aggregate flag carries its own block's tile sum
  && (forall j :: 0 <= j < |agg| && s.status[j].Aggregate? ==> s.status[j].v == agg[j])
  // role 3: a Prefix flag carries its block's inclusive prefix (Safe's fact)
  && (forall j :: 0 <= j < |agg| && s.status[j].Prefix? ==> s.status[j].v == Sum(agg[..j + 1]))
  // role 4: a looking block has added up the tile sums of blocks j + 1 .. b - 1
  // WHY: Safe alone is not inductive. A Look that reads a Prefix publishes acc + v + agg[b], and
  // nothing in Safe says what acc is; this conjunct does, and the Aggregate case keeps it.
  && (forall b :: 0 <= b < |agg| && s.pc[b].Looking? ==>
        -1 <= s.pc[b].j < b && s.pc[b].acc == Sum(agg[..b]) - Sum(agg[..s.pc[b].j + 1]))
}

// MILESTONE (optional: change or delete)
lemma InitInv(agg: seq<int>, s: State)
  requires Init(agg, s)
  ensures Inv(agg, s)
{
}

/* SKELETON · InvStep
  1. SumSnoc: Sum(s[..j + 1]) is Sum(s[..j]) + s[j]. Sum peels off the last element, so this
     needs the extensionality step that says s[..j + 1] without its last element is s[..j].  R2
  2. InvStep: name the step. Next is an exists over the block, so `var b :| Start(...) ||
     Look(...)` gives the block a name, and `if Look(agg, s, s', b)` the branch to work in.
     Start needs no help.                                                                   R3
  3. In the Look branch, two SumSnoc calls, one per case of the flag read (no match needed: a
     call that is not used does no harm). An Aggregate read moves j down by one, so role 4 at
     the new j needs Sum one element longer at the OLD j. A Prefix read publishes block b's
     inclusive prefix, so role 3 at b needs Sum one element longer at b.                 R3, W1
  No step for the Invalid read: the state is unchanged.
  Checkpoints, with the solution's Inv (on a copy, with `tools/check-file <copy>`). The empty
  body: two errors, "a postcondition could not be proved on this return path" at the lemma's
  `{` (related locations: roles 3 and 4). Without the SumSnoc call at the old j: one error at
  the if line (related location: role 4). Without the call at b: one, at the if line (related
  location: role 3). SumSnoc with an empty body: "a postcondition could not be proved on this
  return path" there.
*/

// MILESTONE (optional: change or delete)
lemma SumSnoc(s: seq<int>, j: int)
  requires 0 <= j < |s|
  ensures Sum(s[..j + 1]) == Sum(s[..j]) + s[j]
{
  assert s[..j + 1][..j] == s[..j];
}

// MILESTONE (optional: change or delete)
lemma InvStep(agg: seq<int>, s: State, s': State)
  requires Inv(agg, s) && Next(agg, s, s')
  ensures Inv(agg, s')
{
  var b :| Start(agg, s, s', b) || Look(agg, s, s', b);
  if Look(agg, s, s', b) {
    SumSnoc(agg, s.pc[b].j);
    SumSnoc(agg, b);
  }
}

// MILESTONE (optional: change or delete)
lemma InvSafe(agg: seq<int>, s: State)
  requires Inv(agg, s)
  ensures Safe(agg, s)
{
}

/* SKELETON · BehaviorSafe
  1. Inv holds at every index of a behavior: the milestone InvAt, by induction on k with an if
     on k == 0. k == 0: InitInv at tr[0]. k > 0: InvAt at k - 1 (the induction hypothesis),
     then InvStep at the pair (tr[k - 1], tr[k]), which IsBehavior links by Next.           R4
  2. BehaviorSafe's body: one forall statement over 0 <= k < |tr| with ensures
     Safe(agg, tr[k]); in its body InvAt at k, then InvSafe at tr[k].                        R4
  Checkpoints, with the solution's Inv and milestones (on a copy, with `tools/check-file
  <copy>`). The empty BehaviorSafe: "a postcondition could not be proved on this return path"
  at its `{`. Without the call of InvAt at k - 1: "a precondition for this call could not be
  proved" at the InvStep call, four times (related locations: roles 2, 3 and 4, role 4 twice).
  Without the InvStep call: two errors at the `} else {` line (related locations: roles 3 and
  4). The InitInv and InvSafe calls are not needed: Init and Inv unfold by themselves, but they
  say what the proof uses.
*/

// BEGIN SPEC
lemma BehaviorSafe(agg: seq<int>, tr: seq<State>)
  requires IsBehavior(agg, tr)
  ensures forall k :: 0 <= k < |tr| ==> Safe(agg, tr[k])
// END SPEC
{
  forall k | 0 <= k < |tr| ensures Safe(agg, tr[k]) {
    InvAt(agg, tr, k);
    InvSafe(agg, tr[k]);
  }
}

// MILESTONE (optional: change or delete)
lemma InvAt(agg: seq<int>, tr: seq<State>, k: int)
  requires IsBehavior(agg, tr) && 0 <= k < |tr|
  ensures Inv(agg, tr[k])
{
  if k == 0 {
    InitInv(agg, tr[0]);
  } else {
    InvAt(agg, tr, k - 1);
    InvStep(agg, tr[k - 1], tr[k]);
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The work is Inv (R1). Begin with WF and Safe's fact, run InvStep, and strengthen Inv
    wherever a related location names a conjunct some step breaks. A looking block carries a
    partial sum acc that nothing in Safe describes: that is where the missing fact lives.
    Then InvStep is W1's shape (R2, R3), and BehaviorSafe is R4's.
H2. The four roles in the Inv SKELETON. Role 4 says what acc is when block b reads block j:
    the sum of agg over the blocks j + 1 .. b - 1, as Sum(agg[..b]) minus a shorter prefix.
    InvStep: var b :| Start(agg, s, s', b) || Look(agg, s, s', b); then in the Look branch
    SumSnoc at the old j and at b. InvAt as in R4, then BehaviorSafe by a forall statement.
H3. Role 2: forall j :: 0 <= j < |agg| && s.status[j].Aggregate? ==> s.status[j].v == agg[j]
    Role 4: forall b :: 0 <= b < |agg| && s.pc[b].Looking? ==>
              -1 <= s.pc[b].j < b && s.pc[b].acc == Sum(agg[..b]) - Sum(agg[..s.pc[b].j + 1])
    SumSnoc: assert s[..j + 1][..j] == s[..j];
    InvStep: if Look(agg, s, s', b) { SumSnoc(agg, s.pc[b].j); SumSnoc(agg, b); }
*/
