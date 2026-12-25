// M122 | Register renaming and the free list | 12-18 min | data invariant, inductive invariant, injective map, set cardinality, abstraction function, ghost predicate, computer architecture
// GOAL
//   An out-of-order core renames registers. The ISA here is a toy register-register subset,
//   not a real encoding: one instruction form rd := a op b, op in {Add, Sub}, on NA = 4
//   architectural registers r0..r3 (all four writable: none is hardwired to read 0, unlike
//   RISC-V's x0). The values live in NP = 8 physical registers p0..p7, the physical register
//   file prf. The register alias table rat maps each architectural register r to the physical
//   register rat[r] that holds its current value, and free is the free list: the physical
//   registers that hold no current value. Exec renames and runs one instruction: it reads both
//   operands through rat, writes the result into a free physical register p (the caller picks
//   any p in free), maps rd to p, and returns rd's old physical register to free. Real cores
//   free it only at retirement (when the instruction completes in program order and can no
//   longer be squashed); this model has no speculation, so it frees the register at once.
//   Arch(s) is what the ISA sees, register r holding prf[rat[r]]; ArchStep is the same
//   instruction on the ISA's 4 registers. WF(s) says only that the lengths fit and every index
//   is below NP.
//   Write the body of the ghost predicate Inv. The frozen lemmas are its tests, with empty
//   bodies, so each must follow from WF and Inv by themselves: the start state (rat = [0, 1, 2,
//   3], free = {4, 5, 6, 7}, any prf of length NP) satisfies Inv; Exec keeps WF and Inv and
//   commutes with Arch (renaming is invisible to the ISA); and the free list always holds
//   exactly NP - NA registers, so Exec can always pick a p (the rename stage never stalls on an
//   empty list).
//
// GUIDE
//   Entries R1–R4, W1: one per construct, each an experiment (toggle its step or uncomment its
//   probes, and see what the verifier reports).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The predicate below has a SKELETON: the order in which those entries are used.

// BEGIN SPEC
const NA: nat := 4
const NP: nat := 8

datatype Op = Add | Sub

function Alu(op: Op, x: int, y: int): int {
  match op
  case Add => x + y
  case Sub => x - y
}

ghost function ArchStep(regs: seq<int>, op: Op, rd: nat, a: nat, b: nat): seq<int>
  requires |regs| == NA && rd < NA && a < NA && b < NA
{
  regs[rd := Alu(op, regs[a], regs[b])]
}

datatype R = R(rat: seq<nat>, free: set<nat>, prf: seq<int>)

ghost predicate WF(s: R) {
  && |s.rat| == NA && |s.prf| == NP
  && (forall r :: 0 <= r < NA ==> s.rat[r] < NP)
  && (forall q :: q in s.free ==> q < NP)
}

ghost function Arch(s: R): seq<int>
  requires WF(s)
{
  seq(NA, r requires 0 <= r < NA => s.prf[s.rat[r]])
}

function Start(prf: seq<int>): R {
  R([0, 1, 2, 3], {4, 5, 6, 7}, prf)
}

ghost predicate CanExec(s: R, rd: nat, a: nat, b: nat, p: nat) {
  WF(s) && rd < NA && a < NA && b < NA && p in s.free
}

function Exec(s: R, op: Op, rd: nat, a: nat, b: nat, p: nat): R
  requires CanExec(s, rd, a, b, p)
{
  var v := Alu(op, s.prf[s.rat[a]], s.prf[s.rat[b]]);
  R(s.rat[rd := p], (s.free - {p}) + {s.rat[rd]}, s.prf[p := v])
}
// END SPEC

/* SKELETON · Inv
  Inv is a conjunction, one conjunct per line with a leading &&, so a line can be commented out.
  There is no proof code to write: the lemmas after Inv have frozen empty bodies, and each one
  that fails names the property Inv lacks. Inv is checked on its own, without WF, so bound an
  index into s.rat by |s.rat|, not by NA.
  1. FreeCount asks for the size of the free list: make that a conjunct. Start's {4, 5, 6, 7} is
     a literal whose size the verifier knows, and a set of known size 4 has a member.         R2
  2. ExecOk then fails twice. Exec writes prf[p] for the p it was given: what must be true of
     free so that no architectural register reads p, and the write is invisible to Arch? And
     Exec removes p from free and adds rd's old register: the size stays NP - NA only if that
     register was not free already. One conjunct answers both: say which physical registers
     can never be in free. Shape: forall r :: 0 <= r < |s.rat| ==> …                          R2, R3
  3. ExecOk now fails on the step-2 conjunct itself (its related location is that line): true of
     the start state, but not kept by Exec. Find the state that breaks it: Exec returns rd's old
     register to free while ANOTHER architectural register may still map to it. A supporting
     conjunct rules that state out.                                                       R1, R4, W1
  Checkpoints (every error below except "index out of range" is "a postcondition could not be
  proved on this return path"; its related locations name the ensures and, for an Inv ensures, the
  conjunct that breaks). Inv still true: two errors, ExecOk at ensures Arch(Exec(…)) ==
  ArchStep(…) and FreeCount at ensures |s.free| == NP - NA. Step 1 only: two errors in ExecOk, at
  ensures Inv(Exec(…)) with the related location "this proposition could not be proved" at the
  step-1 conjunct, and at the Arch ensures. Steps 1 and 2: one error, ensures Inv(Exec(…)),
  related location at the step-2 conjunct. Steps 1 and 3 without 2: three errors in ExecOk,
  Inv(Exec(…)) twice (related locations at both conjuncts) and the Arch ensures. Steps 2 and 3
  without 1, or with s.free != {} for step 1: one error, FreeCount at ensures |s.free| == NP - NA.
  The step-2 conjunct bounded by r < NA instead of |s.rat|: one error, "index out of range" at
  that line. Inv := false: one error, in InitInv, related location at false. Try these on a copy:
  tools/check-file <copy>.
*/

// BEGIN SPEC
ghost predicate Inv(s: R)
// END SPEC
{
  && |s.free| == NP - NA
  && (forall r :: 0 <= r < |s.rat| ==> s.rat[r] !in s.free)
  // WHY: Exec frees rd's old register; a second register mapped to it would then read a free one.
  && (forall i, j :: 0 <= i < j < |s.rat| ==> s.rat[i] != s.rat[j])
}

// BEGIN SPEC
lemma InitInv(prf: seq<int>)
  requires |prf| == NP
  ensures WF(Start(prf)) && Inv(Start(prf))
{}

lemma ExecOk(s: R, op: Op, rd: nat, a: nat, b: nat, p: nat)
  requires Inv(s) && CanExec(s, rd, a, b, p)
  ensures WF(Exec(s, op, rd, a, b, p))
  ensures Inv(Exec(s, op, rd, a, b, p))
  ensures Arch(Exec(s, op, rd, a, b, p)) == ArchStep(Arch(s), op, rd, a, b)
{}

lemma FreeCount(s: R)
  requires WF(s) && Inv(s)
  ensures |s.free| == NP - NA
  ensures exists p :: p in s.free
{}
// END SPEC

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Read the stub's two errors: FreeCount wants the size of free (R2), and ExecOk's Arch ensures
    wants the write to prf[p] to be invisible to every architectural register (R3). After that,
    each failing ensures Inv(Exec(…)) has a related location: the conjunct Exec breaks (R4).
H2. Three conjuncts. One is the size of free, as FreeCount states it. One says which physical
    registers can never be in free: it makes the write to prf[p] invisible, and it makes adding
    rd's old register grow free - {p} by one. The third only supports the second (R4): ask what
    rat must satisfy so that rd's old register may be freed (R1).
H3. The second conjunct: && (forall r :: 0 <= r < |s.rat| ==> s.rat[r] !in s.free)
    With it, ExecOk still fails at this line: Exec frees rd's old register while another
    architectural register may map to the same one. Rule that out with a conjunct over pairs.
*/
