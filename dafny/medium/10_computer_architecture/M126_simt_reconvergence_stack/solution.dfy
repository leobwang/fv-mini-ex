// M126 | SIMT reconvergence stack | 10-15 min | inductive invariant, invariant strengthening, two-binder forall, adjacent-pair forall, set operations, computer architecture
// GOAL
//   One GPU warp runs 32 lanes (threads, Lane = 0..31) in lockstep. Divergent branches are run
//   with an immediate-post-dominator (IPDOM) reconvergence stack; the immediate post-dominator of
//   a branch is the first instruction that every path from the branch must reach, where its two
//   sides rejoin. Subset modelled: one warp, no function calls, no barriers, and the
//   reconvergence pc rpc is a parameter of the branch (any value; no control-flow graph). A mask
//   is the set of lanes that take part (hardware keeps it as a 32-bit word; here it is a
//   set<Lane>). The stack st is a seq<Entry(pc, rpc, mask)>: pc is the next instruction (an
//   index, so the fall-through is pc + 1), rpc is the reconvergence pc where the entry's lanes
//   rejoin the lanes below, and the top entry Top(st) = st[|st| - 1] is the one that runs. The
//   warp starts as [Entry(pc0, -1, launch)]: pc0 is the first instruction and launch, the mask
//   it started with, is at the bottom. Branch(st, taken, target, rpc) splits the top's mask
//   into its lanes in taken (they go to target) and the rest (they fall through); if one side
//   is empty only the top's pc moves, otherwise the top becomes the reconvergence entry
//   (pc := rpc) and the fall-through and taken entries are pushed on it, both with that rpc.
//   Pop drops a top entry that reached its rpc, never the bottom one. Advance moves the top's
//   pc anywhere (straight-line code, jumps).
//   Safe(st, launch) is the frozen safety property: the bottom mask is launch, the active lanes
//   (the top mask) lie in launch and never partly overlap a pending entry below, and if the top
//   shares a lane with the entry just below, that entry resumes exactly at the top's rpc.
//   Write Inv(st, launch). The frozen lemmas have empty bodies and must then verify: InitInv,
//   BranchOk, PopOk and AdvanceOk (each step keeps Inv), and InvSafe (Inv ==> Safe).
//
// GUIDE
//   Entries R1–R4, W1: one per construct, each an experiment (toggle its step, see the error it
//   fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The predicate Inv below has a SKELETON: the order in which those entries are used.

// BEGIN SPEC
type Lane = l: nat | l < 32

datatype Entry = Entry(pc: int, rpc: int, mask: set<Lane>)

function Top(st: seq<Entry>): Entry
  requires |st| >= 1
{
  st[|st| - 1]
}

function Branch(st: seq<Entry>, taken: set<Lane>, target: int, rpc: int): seq<Entry>
  requires |st| >= 1
{
  var e := Top(st);
  var t := e.mask * taken;
  var n := e.mask - taken;
  if n == {} then st[|st| - 1 := e.(pc := target)]
  else if t == {} then st[|st| - 1 := e.(pc := e.pc + 1)]
  else st[|st| - 1 := e.(pc := rpc)] + [Entry(e.pc + 1, rpc, n), Entry(target, rpc, t)]
}

function Pop(st: seq<Entry>): seq<Entry>
  requires |st| >= 2 && Top(st).pc == Top(st).rpc
{
  st[..|st| - 1]
}

function Advance(st: seq<Entry>, pc: int): seq<Entry>
  requires |st| >= 1
{
  st[|st| - 1 := Top(st).(pc := pc)]
}

ghost predicate Safe(st: seq<Entry>, launch: set<Lane>)
{
  && |st| >= 1
  && st[0].mask == launch
  && Top(st).mask <= launch
  && (forall i :: 0 <= i < |st| - 1 ==> Top(st).mask * st[i].mask == {} || Top(st).mask <= st[i].mask)
  && (|st| >= 2 && Top(st).mask * st[|st| - 2].mask != {} ==> st[|st| - 2].pc == Top(st).rpc)
}
// END SPEC

/* SKELETON · Inv
  1. Start from Safe: Inv must imply it (InvSafe), so copy its five lines, one conjunct per
     line, each starting with &&. Run the file: BranchOk and AdvanceOk pass, PopOk fails.      R1
  2. Read PopOk's related locations: they name the Safe lines that the new top breaks. Safe
     speaks about the top only; after a Pop, the old second entry is the top, and nothing
     recorded how IT relates to the entries below it. Rewrite each such line about every
     entry that can come to the top, against exactly the entries the line compares the top
     with: all the entries below it (R1), only the one just below it (R2), or nothing, a
     line about the top alone, which then holds for every entry (W1).                  R1, R2, W1
  3. Check each generalized line on a Branch: the top becomes the reconvergence entry, and
     two entries are pushed on it whose masks are the two halves of its mask.              R3, R4
     A line that is false in some reachable state fails BranchOk with the related location on
     that line: then you generalized too far.                                                  R2
  4. Delete the copied Safe lines that the generalized ones imply; InvSafe tells you if one
     was still needed.                                                                         R1
  Checkpoints (each "a postcondition could not be proved on this return path"; related
  locations as listed). Inv still true: InvSafe, at each of Safe's five lines. Inv = Safe's
  five lines: PopOk, at the last three (the top inside launch, the forall, the resume line).
  Every pair i < j, but the launch line only for the top: PopOk, at Top(st).mask <= launch;
  with no launch line at all: InvSafe, at Safe's Top(st).mask <= launch. The resume line for
  every pair i < j: BranchOk, at that line of Inv. The mask relation only for adjacent
  entries: InvSafe, at Safe's forall line. Try your own Inv on a copy with
  tools/check-file <copy>.
*/

// BEGIN SPEC
ghost predicate Inv(st: seq<Entry>, launch: set<Lane>)
// END SPEC
{
  && |st| >= 1
  && st[0].mask == launch
  && (forall i :: 0 <= i < |st| ==> st[i].mask <= launch)
  && (forall i, j :: 0 <= i < j < |st| ==> st[i].mask * st[j].mask == {} || st[j].mask <= st[i].mask)
  // WHY: Safe's resume line holds for adjacent entries only. Stated for every pair i < j it is
  // false after two nested branches (a deep entry's pc is the OUTER rpc), and BranchOk fails.
  && (forall j :: 0 < j < |st| ==> st[j - 1].mask * st[j].mask == {} || st[j - 1].pc == st[j].rpc)
}

// BEGIN SPEC
lemma InitInv(pc0: int, launch: set<Lane>)
  ensures Inv([Entry(pc0, -1, launch)], launch)
{}

lemma BranchOk(st: seq<Entry>, launch: set<Lane>, taken: set<Lane>, target: int, rpc: int)
  requires Inv(st, launch) && |st| >= 1
  ensures Inv(Branch(st, taken, target, rpc), launch)
{}

lemma PopOk(st: seq<Entry>, launch: set<Lane>)
  requires Inv(st, launch) && |st| >= 2 && Top(st).pc == Top(st).rpc
  ensures Inv(Pop(st), launch)
{}

lemma AdvanceOk(st: seq<Entry>, launch: set<Lane>, pc: int)
  requires Inv(st, launch) && |st| >= 1
  ensures Inv(Advance(st, pc), launch)
{}

lemma InvSafe(st: seq<Entry>, launch: set<Lane>)
  requires Inv(st, launch)
  ensures Safe(st, launch)
{}
// END SPEC

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Safe alone is not inductive (R1): a Pop exposes an entry whose relation to the deeper
    entries was never recorded. Generalize each Safe line from "the top" to "every entry in
    the top's position" (R1 for "every entry below", R2 for "the entry just below", W1 for a
    line about the top alone).
H2. Five lines: the stack is nonempty; the bottom mask is launch; every mask lies in launch
    (W1); every pair i < j is disjoint or the upper mask lies in the lower one (R1); every
    adjacent pair is disjoint or the lower entry's pc is the upper entry's rpc (R2). The resume
    relation is NOT true for every pair: after two nested branches, a deep entry's pc is an
    outer rpc.
H3. && |st| >= 1
    && st[0].mask == launch
    && (forall i :: 0 <= i < |st| ==> st[i].mask <= launch)
    && (forall i, j :: 0 <= i < j < |st| ==> st[i].mask * st[j].mask == {} || st[j].mask <= st[i].mask)
    && (forall j :: 0 < j < |st| ==> st[j - 1].mask * st[j].mask == {} || st[j - 1].pc == st[j].rpc)
*/
