// M178 | Stack-map bytecode checker | 10-15 min | sequence built by a loop, pointwise invariant against a ghost recursion, sequence equality as a fact, function preconditions, early return from a check loop
// GOAL
//   A JVM type-checks bytecode before running it (JVMS 4.10.1, the type-checking verifier).
//   Named subset: the 11 instructions of Instr, two types (Int, Ref), no subtyping, calls or
//   exceptions. A Frame lists the types on the operand stack (top = last element) and in the
//   local slots. The compiler ships a StackMapTable smt: smt[pc] is Some(f), a claimed frame f
//   just before instruction pc, or None. Option<T> = None | Some(value) is defined in the spec.
//   The frames left out are computed, not guessed: Out(i, f) is the frame instruction i leaves
//   for the next pc when it runs in frame f, and Fill(prog, smt, pc) is the frame at pc: the
//   shipped one if there is one, else InitFrame (empty stack, four Int locals) at pc 0, else
//   Out(prog[pc - 1], Fill(prog, smt, pc - 1)). Full(prog, smt) is the table of all of them.
//   Simplification: the real format (JVMS 4.7.4) must give a frame at every branch target and
//   after Jmp or Halt, which lets the JVM check in one pass; here any pc may omit its frame, so
//   the checker first builds the full table, then checks it.
//   LocalOk(prog, m, pc) checks one instruction against a full table m: the frame m[pc] has the
//   right shape (NumLocals = 4 locals, at most MaxStack = 8 stack entries), the operands have the
//   right types (a local index below NumLocals, a field index below NumFields = 2), and every
//   successor t (pc + 1, or a jump target) satisfies Goes: t is a pc of the program and m[t] is
//   exactly the frame the instruction leaves. So running past the last instruction fails.
//   WellTyped(prog, m): one frame per instruction, a nonempty program, m[0] == InitFrame, and
//   LocalOk at every pc. prog and smt come from an untrusted class file: any instructions, any
//   shipped frames, any lengths. Write CheckStackMap: ok exactly when the sizes match and
//   WellTyped(prog, Full(prog, smt)) holds, and on success m is the full table (the input a
//   run-time machine trusts). Out, LocalOk, Goes and InitFrame are compiled, so code may call
//   them; Fill, Full and WellTyped are ghost: specs and invariants may use them, code may not.
//
// GUIDE
//   Entries R1–R5: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method below has a SKELETON: the order in which those entries are used.

/* SKELETON · CheckStackMap
  1. Reject a table of the wrong size first: Fill and Full may be used only once
     |smt| == |prog| is known.                                                               R1
  2. Pass 1 builds m: for pc := 0 to |prog|, append the frame at pc. Two invariants: one that
     says how long m is (it lets you read the previous frame), and one that says every frame
     built so far is the one Fill gives.                                                     R4
     The new frame follows Fill case by case, in Fill's order: the shipped frame first (it
     wins even at pc 0), then the start frame, then Out of the previous instruction applied to
     the previous frame you built (m's, not Fill's: Fill is ghost).                          R4
  3. After pass 1, state that m IS the full table, as one sequence equality. The facts that
     pass 2 learns about m then count as facts about Full.                                   R5
  4. The start test, in this order: an empty program, then m[0].                             R1
  5. Pass 2 checks m: for pc := 0 to |prog|, one invariant (every pc checked so far passed
     LocalOk), and return false at the first pc that fails.                              R2, R3
  6. After pass 2 every pc passed: ok is true.                                               R2
  Checkpoints. Without the length invariant: "index out of range" on the previous frame and in
  the other invariant, "this invariant could not be proved to be maintained by the loop" on
  the other invariant, and "assertion might not hold" on the step-3 equality. Without the
  "every frame is Fill's" invariant: "assertion might not hold" on the step-3 equality. An
  update that never reads smt, or that tests pc == 0 before the shipped frame: "this invariant
  could not be proved to be maintained by the loop" on the "every frame is Fill's" invariant.
  An update that calls Fill for the previous frame: rejected before verification, "ghost
  variables such as f are allowed only in specification contexts". Without the step-3
  equality: "a postcondition could not be proved on this return path" at the return inside
  pass 2, on ok <==> …. Without the size test (step 1): "function precondition could not be
  proved" on the Fill invariant (related location: Fill's requires) and on the step-3 equality
  (Full's requires), "index out of range" on smt[pc], and the postcondition error on
  ok <==> … at the end. Testing m[0] first, or without the empty-program test: "index out of
  range" on m[0]. Without the m[0] test: the postcondition error on ok <==> … at the end.
  Without the pass-2 invariant: the same error at the end. Setting a flag instead of returning
  (ok := true before pass 2, ok := false in the body, nothing after): "this invariant could not
  be proved to be maintained by the loop" on the pass-2 invariant, and the postcondition error
  on ok <==> … at the end. Writing ok := WellTyped(prog, m): rejected before verification, "a
  call to a ghost predicate is allowed only in specification contexts".
*/

// BEGIN SPEC
const MaxStack := 8
const NumLocals := 4
const NumFields := 2

datatype Ty = Int | Ref

datatype Frame = Frame(stack: seq<Ty>, locals: seq<Ty>)

// PushInt k: push an Int.  Pop: drop the top.  Add: pop two Ints, push an Int.
// Load x: push the type of local x.  Store x: pop the top into local x.
// Jmp t: go to t.  Jz t: pop an Int, go to t or to the next pc.
// New: push a Ref to a fresh object.  GetF f: pop a Ref, push field f (an Int).
// PutF f: pop an Int and the Ref below it.  Halt: stop.
datatype Instr =
  | PushInt(k: int) | Pop | Add | Load(x: int) | Store(x: int)
  | Jmp(t: int) | Jz(t: int) | New | GetF(f: int) | PutF(f: int) | Halt

const InitFrame := Frame([], [Int, Int, Int, Int])

predicate Goes(m: seq<Frame>, t: int, f: Frame)
{
  0 <= t < |m| && m[t] == f
}

predicate LocalOk(prog: seq<Instr>, m: seq<Frame>, pc: int)
  requires |m| == |prog| && 0 <= pc < |prog|
{
  var st := m[pc].stack;
  var lo := m[pc].locals;
  var n := |st|;
  |lo| == NumLocals && n <= MaxStack &&
  match prog[pc]
  case PushInt(_) => n < MaxStack && Goes(m, pc + 1, Frame(st + [Int], lo))
  case Pop        => n >= 1 && Goes(m, pc + 1, Frame(st[..n - 1], lo))
  case Add        => n >= 2 && st[n - 1] == Int && st[n - 2] == Int
                     && Goes(m, pc + 1, Frame(st[..n - 1], lo))
  case Load(x)    => 0 <= x < NumLocals && n < MaxStack && Goes(m, pc + 1, Frame(st + [lo[x]], lo))
  case Store(x)   => 0 <= x < NumLocals && n >= 1
                     && Goes(m, pc + 1, Frame(st[..n - 1], lo[x := st[n - 1]]))
  case Jmp(t)     => Goes(m, t, m[pc])
  case Jz(t)      => n >= 1 && st[n - 1] == Int
                     && Goes(m, t, Frame(st[..n - 1], lo)) && Goes(m, pc + 1, Frame(st[..n - 1], lo))
  case New        => n < MaxStack && Goes(m, pc + 1, Frame(st + [Ref], lo))
  case GetF(f)    => 0 <= f < NumFields && n >= 1 && st[n - 1] == Ref
                     && Goes(m, pc + 1, Frame(st[..n - 1] + [Int], lo))
  case PutF(f)    => 0 <= f < NumFields && n >= 2 && st[n - 1] == Int && st[n - 2] == Ref
                     && Goes(m, pc + 1, Frame(st[..n - 2], lo))
  case Halt       => true
}

ghost predicate WellTyped(prog: seq<Instr>, m: seq<Frame>)
{
  |m| == |prog| && |prog| > 0 && m[0] == InitFrame
  && forall pc :: 0 <= pc < |prog| ==> LocalOk(prog, m, pc)
}

datatype Option<T> = None | Some(value: T)

// The frame instruction i leaves for pc + 1 when it runs in frame f: the frame LocalOk asks
// of pc + 1. Where LocalOk's own tests fail, and for Jmp and Halt (no fall-through), it is f.
function Out(i: Instr, f: Frame): Frame
{
  var st := f.stack;
  var lo := f.locals;
  var n := |st|;
  match i
  case PushInt(_) => Frame(st + [Int], lo)
  case Pop        => if n >= 1 then Frame(st[..n - 1], lo) else f
  case Add        => if n >= 2 then Frame(st[..n - 1], lo) else f
  case Load(x)    => if 0 <= x < |lo| then Frame(st + [lo[x]], lo) else f
  case Store(x)   => if 0 <= x < |lo| && n >= 1 then Frame(st[..n - 1], lo[x := st[n - 1]]) else f
  case Jmp(_)     => f
  case Jz(_)      => if n >= 1 then Frame(st[..n - 1], lo) else f
  case New        => Frame(st + [Ref], lo)
  case GetF(_)    => if n >= 1 then Frame(st[..n - 1] + [Int], lo) else f
  case PutF(_)    => if n >= 2 then Frame(st[..n - 2], lo) else f
  case Halt       => f
}

// Fill(prog, smt, pc): the frame at pc in the full table. The shipped frame if smt has one;
// otherwise InitFrame at pc 0, and elsewhere the frame instruction pc - 1 leaves.
ghost function Fill(prog: seq<Instr>, smt: seq<Option<Frame>>, pc: int): Frame
  requires |smt| == |prog| && 0 <= pc < |prog|
  decreases pc
{
  match smt[pc]
  case Some(f) => f
  case None    => if pc == 0 then InitFrame else Out(prog[pc - 1], Fill(prog, smt, pc - 1))
}

ghost function Full(prog: seq<Instr>, smt: seq<Option<Frame>>): seq<Frame>
  requires |smt| == |prog|
{
  seq(|prog|, pc requires 0 <= pc < |prog| => Fill(prog, smt, pc))
}

method CheckStackMap(prog: seq<Instr>, smt: seq<Option<Frame>>) returns (ok: bool, m: seq<Frame>)
  ensures ok <==> |smt| == |prog| && WellTyped(prog, Full(prog, smt))
  ensures ok ==> m == Full(prog, smt)
// END SPEC
{
  if |smt| != |prog| {
    return false, [];
  }
  m := [];
  for pc := 0 to |prog|
    invariant |m| == pc
    invariant forall j :: 0 <= j < pc ==> m[j] == Fill(prog, smt, j)
  {
    var f := if smt[pc].Some? then smt[pc].value
             else if pc == 0 then InitFrame
             else Out(prog[pc - 1], m[pc - 1]);
    m := m + [f];
  }
  assert m == Full(prog, smt);  // WHY: equal frame by frame is not yet one term
  if |prog| == 0 || m[0] != InitFrame {
    return false, m;
  }
  for pc := 0 to |prog|
    invariant forall j :: 0 <= j < pc ==> LocalOk(prog, m, j)
  {
    if !LocalOk(prog, m, pc) {
      return false, m;
    }
  }
  ok := true;
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. LocalOk needs a whole table, so build it before checking anything: Fill says how, one pc
    at a time, from the frame before. Two loops: build (W1 is this loop, with no shipped
    entries), then check (R2, R3).
H2. Pass 1 has the R4 pair of invariants, the length of m and "each built frame is Fill's", and
    an update with Fill's three cases in Fill's order. Then the R5 equality m == Full(prog, smt).
    Pass 2 has the R2 invariant and the R3 return.
H3. invariant |m| == pc
    invariant forall j :: 0 <= j < pc ==> m[j] == Fill(prog, smt, j)
    (the new frame: smt[pc].value if smt[pc].Some?, else InitFrame if pc == 0,
     else Out(prog[pc - 1], m[pc - 1]))
*/
