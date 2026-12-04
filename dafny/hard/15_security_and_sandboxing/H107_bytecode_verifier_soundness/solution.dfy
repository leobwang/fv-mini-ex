// H107 | Verified bytecode never gets stuck | 30-60 min | inductive invariant design, preservation by case split, quantifier instantiation, induction on fuel, well-formed ghost predicates, milestones
// GOAL
//   M178 checked bytecode; now it runs. The JVM's type-checking verifier (JVMS 4.10.1) accepts
//   code only when its StackMapTable checks, and the run-time machine then skips its own type
//   checks. Prove that skipping them is safe. Named subset: the 11 instructions of Instr, two
//   types (Int, Ref), no subtyping, calls, exceptions or uninitialized objects. The checker part
//   of the spec is M178's, copied unchanged: a Frame m[pc] lists the claimed types on the
//   operand stack (top = last element, at most MaxStack = 8) and in the NumLocals = 4 local
//   slots just before instruction pc; LocalOk(prog, m, pc) checks instruction pc against m[pc]
//   and its successors' frames; WellTyped(prog, m) is one frame per instruction, a nonempty
//   program, m[0] == InitFrame (empty stack, four Int locals) and LocalOk at every pc.
//   The machine: a value Val is I(i), an int, or R(a), a reference to heap object a. A State is
//   Running(pc, stack, locals, heap), Halted or Stuck; heap[a] is object a's list of int fields,
//   and New appends an object of NumFields = 2 zero fields. Step(prog, s) runs one instruction
//   and gives Stuck when a run-time check fails: pc outside the program, stack underflow or
//   overflow, an operand of the wrong kind (I where R is needed, or the reverse), a local or
//   field index out of range, a dangling reference (a >= |heap|). Halted and Stuck step to
//   themselves.
//   Run(prog, s, n) is n steps from s (fuel n); Init is pc 0, an empty stack, four I(0) locals
//   and an empty heap. RefsValid(s): every R(a) on the stack or in a local has a < |heap|.
//   The attacker writes the class file: any prog and any claimed frames m that the checker
//   accepts, and any fuel n. Prove VerifiedSafe: for every n, the run is not Stuck, and while it
//   runs no reference is forged or dangling (safety only: nothing about halting).
//   The proof is by an invariant: Inv below is yours to write (a hole, outside the spec), and
//   the four lemmas after it are MILESTONES over it. RunInv carries {:induction false}: Dafny's
//   automatic induction would otherwise make its recursive call for you.
//
// GUIDE
//   Entries R1–R5 and W1 (an invariant proof for a machine with a height table instead of typed
//   frames): one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The lemma below has a SKELETON: the order in which those entries are used. Each MILESTONE
//   has its own short plan.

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

// A value is an int or a reference: the address of an object in the heap.
datatype Val = I(i: int) | R(a: nat)

// The heap is a list of objects; object a is heap[a], a list of int fields.
datatype State =
  | Running(pc: int, stack: seq<Val>, locals: seq<Val>, heap: seq<seq<int>>)
  | Halted
  | Stuck

const Init := Running(0, [], [I(0), I(0), I(0), I(0)], [])

// One instruction. Every check that fails gives Stuck.
function Step(prog: seq<Instr>, s: State): State
{
  if !s.Running? then s
  else if !(0 <= s.pc < |prog|) then Stuck
  else
    var pc := s.pc;
    var st := s.stack;
    var lo := s.locals;
    var h := s.heap;
    var n := |st|;
    match prog[pc]
    case PushInt(k) =>
      if n < MaxStack then Running(pc + 1, st + [I(k)], lo, h) else Stuck
    case Pop =>
      if n >= 1 then Running(pc + 1, st[..n - 1], lo, h) else Stuck
    case Add =>
      if n >= 2 && st[n - 1].I? && st[n - 2].I?
      then Running(pc + 1, st[..n - 2] + [I(st[n - 2].i + st[n - 1].i)], lo, h) else Stuck
    case Load(x) =>
      if 0 <= x < |lo| && n < MaxStack then Running(pc + 1, st + [lo[x]], lo, h) else Stuck
    case Store(x) =>
      if 0 <= x < |lo| && n >= 1 then Running(pc + 1, st[..n - 1], lo[x := st[n - 1]], h) else Stuck
    case Jmp(t) =>
      Running(t, st, lo, h)
    case Jz(t) =>
      if n >= 1 && st[n - 1].I?
      then Running(if st[n - 1].i == 0 then t else pc + 1, st[..n - 1], lo, h) else Stuck
    case New =>
      if n < MaxStack then Running(pc + 1, st + [R(|h|)], lo, h + [seq(NumFields, _ => 0)])
      else Stuck
    case GetF(f) =>
      if n >= 1 && st[n - 1].R? && st[n - 1].a < |h| && 0 <= f < |h[st[n - 1].a]|
      then Running(pc + 1, st[..n - 1] + [I(h[st[n - 1].a][f])], lo, h) else Stuck
    case PutF(f) =>
      if n >= 2 && st[n - 1].I? && st[n - 2].R? && st[n - 2].a < |h| && 0 <= f < |h[st[n - 2].a]|
      then Running(pc + 1, st[..n - 2], lo, h[st[n - 2].a := h[st[n - 2].a][f := st[n - 1].i]])
      else Stuck
    case Halt =>
      Halted
}

// n steps from s (fuel n).
function Run(prog: seq<Instr>, s: State, n: nat): State
  decreases n
{
  if n == 0 then s else Run(prog, Step(prog, s), n - 1)
}

// Every reference on the stack or in a local points into the heap.
ghost predicate RefsValid(s: State)
  requires s.Running?
{
  (forall k :: 0 <= k < |s.stack| ==> (s.stack[k].R? ==> s.stack[k].a < |s.heap|))
  && (forall k :: 0 <= k < |s.locals| ==> (s.locals[k].R? ==> s.locals[k].a < |s.heap|))
}
// END SPEC

// MILESTONE (optional: change or delete)
// The inductive invariant: what holds in every state a checked program reaches. Write its body.
// Its roles: state shape, sizes, stack typing, locals typing, ref validity, heap shape. Order
// them so the body is well-formed (R1).
// Checkpoints: see the SKELETON below.
ghost predicate Inv(prog: seq<Instr>, m: seq<Frame>, s: State)
{
  s.Halted? ||
  (s.Running? && |m| == |prog| && 0 <= s.pc < |prog|
   && |s.stack| == |m[s.pc].stack| && |s.locals| == |m[s.pc].locals|
   && (forall k :: 0 <= k < |s.stack| ==> (s.stack[k].I? <==> m[s.pc].stack[k] == Int))
   && (forall k :: 0 <= k < |s.locals| ==> (s.locals[k].I? <==> m[s.pc].locals[k] == Int))
   && RefsValid(s)
   && (forall a :: 0 <= a < |s.heap| ==> |s.heap[a]| == NumFields))
}

// MILESTONE (optional: change or delete)
// The start state satisfies Inv.
lemma InitInv(prog: seq<Instr>, m: seq<Frame>)
  requires WellTyped(prog, m)
  ensures Inv(prog, m, Init)
{
}

// MILESTONE (optional: change or delete)
// One step of a checked program keeps Inv: the case split over the 11 instructions (R2, R3).
lemma Preserve(prog: seq<Instr>, m: seq<Frame>, s: State)
  requires WellTyped(prog, m) && Inv(prog, m, s)
  ensures Inv(prog, m, Step(prog, s))
{
  if s.Running? {
    assert LocalOk(prog, m, s.pc);  // WHY: WellTyped's forall is used only at a LocalOk term
  }
}

// MILESTONE (optional: change or delete)
// Inv gives the two safety facts.
lemma InvSafe(prog: seq<Instr>, m: seq<Frame>, s: State)
  requires Inv(prog, m, s)
  ensures !s.Stuck? && (s.Running? ==> RefsValid(s))
{
}

// MILESTONE (optional: change or delete)
// Inv along the whole run, from any state that satisfies it (R4).
// Keep {:induction false}: without it Dafny makes the recursive call for you, the lemma
// verifies with that call deleted, and R4 is never practiced.
lemma {:induction false} RunInv(prog: seq<Instr>, m: seq<Frame>, s: State, n: nat)
  requires WellTyped(prog, m) && Inv(prog, m, s)
  ensures Inv(prog, m, Run(prog, s, n))
  decreases n
{
  if n > 0 {
    Preserve(prog, m, s);
    RunInv(prog, m, Step(prog, s), n - 1);
  }
}

/* SKELETON · VerifiedSafe
  The statement is about Init only, and Run(prog, Init, n) is Run from the NEXT state, which is
  not Init: an induction on n straight on VerifiedSafe has nothing to use. Generalize to an
  invariant of every reachable state, prove the three obligations (start, step, safety), and
  carry it along the run. Prove the milestones above first, or your own versions of them:
  1. Inv: the six roles named in its comment. The design is the problem: a role is needed
     exactly when some run-time check of Step depends on it, so walk the 11 cases of Step and
     ask, for each check, what at this pc makes it pass.                                        R1
  2. InitInv: Init satisfies Inv.
  3. Preserve: one step keeps Inv.                                                          R2, R3
  4. InvSafe: Inv rules out Stuck and gives RefsValid.
  5. RunInv: induction on the fuel.                                                         R4, W1
  6. VerifiedSafe: the general lemma at Init.                                               R5, W1
  Checkpoints (each one change to a working proof).
  - The stub as given (Inv still `true`, empty bodies): six errors, all "a postcondition could
    not be proved on this return path", three at InvSafe and three at VerifiedSafe. InitInv,
    Preserve and RunInv already verify, because any lemma about `true` does: an empty milestone
    that passes is not done until Inv is.
  - "index out of range" inside Inv: an index in the body is not known to be in range from the
    conjuncts before it (R1).
  - One error at Preserve, "a postcondition could not be proved on this return path", related
    location Inv's first line: Inv at the next state is not known for some instruction. Either
    a role is missing from Inv, or Preserve has not given the verifier the frame check it needs
    (R2). The error names neither the conjunct nor the instruction; the cheatsheet's Traps show
    how to find the instruction.
  - InvSafe fails, related location `!s.Stuck?`: Inv lets Stuck in. Related location a forall
    of RefsValid: Inv does not carry the reference facts.
  - "destructor 'pc' can only be applied to datatype values constructed by 'Running'": a use of
    s.pc where s.Running? is not known.
  - "a precondition for this call could not be proved" at a call, related location Inv in the
    callee's requires: Inv of the state passed is not known yet there (in RunInv W1, in
    VerifiedSafe R5).
  - RunInv: "a postcondition could not be proved on this return path": the induction
    hypothesis is not used (R4). "cannot prove termination; try supplying a decreases clause":
    the measure (R4).
  - VerifiedSafe empty: three postcondition errors, one on each ensures and a second on the
    RefsValid one (one per forall of RefsValid).
*/

// BEGIN SPEC
lemma VerifiedSafe(prog: seq<Instr>, m: seq<Frame>, n: nat)
  requires WellTyped(prog, m)
  ensures !Run(prog, Init, n).Stuck?
  ensures Run(prog, Init, n).Running? ==> RefsValid(Run(prog, Init, n))
// END SPEC
{
  InitInv(prog, m);
  RunInv(prog, m, Init, n);
  InvSafe(prog, m, Run(prog, Init, n));
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Do not induct on VerifiedSafe: prove an invariant, as W1 does for its height table. Inv must
    carry, for the current pc, every fact that a run-time check of Step needs and that the frame
    at pc does not give by itself. LocalOk checks a field index against NumFields, Step against
    the object's own length |heap[a]|, and only Step checks that a reference points into the
    heap: those two facts must be in Inv too (R1). Preserve needs LocalOk at s.pc, which sits
    inside WellTyped's forall (R2); RunInv is W1's GRun (R4).
H2. Inv: Halted (Halt leads there), or Running with |m| == |prog| and pc in range; the stack and
    the locals exactly as long as m[pc]'s; each stack value and each local of the kind the frame
    says (I for Int, R for Ref); RefsValid(s); every heap object NumFields long.
    Preserve: inside `if s.Running?`, assert LocalOk at s.pc.
    RunInv: decreases n; for n > 0, Preserve, then RunInv at Step(prog, s) and n - 1.
    VerifiedSafe: RunInv at Init (InitInv before it and InvSafe after it are optional).
H3. Inv:  s.Halted? ||
          (s.Running? && |m| == |prog| && 0 <= s.pc < |prog|
           && |s.stack| == |m[s.pc].stack| && |s.locals| == |m[s.pc].locals|
           && (forall k :: 0 <= k < |s.stack| ==> (s.stack[k].I? <==> m[s.pc].stack[k] == Int))
           && (forall k :: 0 <= k < |s.locals| ==> (s.locals[k].I? <==> m[s.pc].locals[k] == Int))
           && RefsValid(s)
           && (forall a :: 0 <= a < |s.heap| ==> |s.heap[a]| == NumFields))
    Preserve:  if s.Running? { assert LocalOk(prog, m, s.pc); }
    RunInv:  decreases n
             { if n > 0 { Preserve(prog, m, s); RunInv(prog, m, Step(prog, s), n - 1); } }
    VerifiedSafe:  InitInv(prog, m); RunInv(prog, m, Init, n); InvSafe(prog, m, Run(prog, Init, n));
*/
