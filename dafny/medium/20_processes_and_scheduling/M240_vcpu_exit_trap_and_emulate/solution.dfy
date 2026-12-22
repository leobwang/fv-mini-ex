// M240 | vCPU exits: trap-and-emulate equals native | 10-15 min | match on constants, multi-field datatype update, tuple results, set union, induction false, induction with a changing argument, virtualization, VMX exits
// GOAL
//   A hypervisor runs a guest on a virtual CPU (vCPU) with Intel VMX. The guest's state is
//   G(rip, rax, rbx, rcx, rdx, halted, io): the instruction pointer, four registers, whether the
//   guest has halted, and io, the (port, value) pairs it has written to I/O ports so far. An
//   Instr is Mov(v) (mov eax, v), Cpuid, Out(port) (out port, eax), Hlt, or Load(gpa) (load eax
//   from guest-physical address gpa). Len(i) is i's length in bytes, CpuidLeaf(leaf) the virtual
//   CPU's CPUID table (rax, rbx, rcx, rdx for leaf rax), Mem(gpa) the guest's memory, and
//   Native(g, i) what i does on bare metal (a halted guest does nothing). ept is the set of
//   guest-physical addresses the extended page tables (EPT) map. Hw(g, ept, i) is the CPU in
//   guest mode: a halted guest stays as it is (Ran(g)); otherwise Mov, and a Load from a mapped
//   address, run natively (Ran), and every other instruction makes a VM exit
//   Exit(ExitInfo(reason, len, qual)) to the hypervisor, with Intel's exit reason (10 CPUID,
//   12 HLT, 30 I/O instruction, 48 EPT violation), len = VM_EXIT_INSTRUCTION_LEN and qual = the
//   exit qualification. Three model simplifications: for I/O qual is the port alone (real
//   hardware puts it in bits 31:16, beside size and direction, for both encodings of OUT); on
//   an EPT violation qual is the faulting address (real hardware reports it in
//   GUEST_PHYSICAL_ADDRESS); and len is always filled in (real hardware leaves it undefined on
//   an EPT violation). Write HandleExit(g, ept, x), the hypervisor's exit handler: from the
//   guest state and the exit alone, it emulates CPUID, HLT and OUT, moves rip past the
//   instruction and leaves ept as it is; on an EPT violation it maps the faulting address into
//   ept and leaves the guest as it is. VStep(g, ept, i) runs one instruction virtualized: Hw,
//   then HandleExit on an exit, and after an EPT violation one VM entry that re-executes i (if
//   that exits again, i is lost). VRun and NRun run a program front to back, virtualized and
//   natively. Then prove Equiv: the virtualized run ends in the same guest state as the native
//   run, from any guest state and any EPT. Each exit is handled with the vCPU stopped: nothing
//   else runs meanwhile. VMX subset: these four exit reasons only; no interrupts, no MMIO
//   emulation, no VMCS fields beyond reason, len and qual. Emulates is a frozen test, one
//   ensures per instruction that exits, each on the whole pair VStep returns: the native guest
//   state, and the EPT (unchanged, or with gpa added after a faulting load). It needs nothing
//   from you. Equiv carries {:induction false}, so Dafny does not do the induction by itself.
//
// GUIDE
//   Entries R1–R5, W1: one per construct, each an experiment (toggle its step, see the error it
//   fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each declaration below with a hole has a SKELETON: the order in which those entries are used.

// BEGIN SPEC
// A guest vCPU: rip, four registers, the halted flag, and the (port, value) pairs written so far.
datatype G = G(rip: int, rax: int, rbx: int, rcx: int, rdx: int, halted: bool, io: seq<(int, int)>)

// mov eax, v; cpuid; out port, eax; hlt; mov eax, [gpa].
datatype Instr = Mov(v: int) | Cpuid | Out(port: int) | Hlt | Load(gpa: int)

// Encoded length in bytes: B8 imm32; 0F A2; E7 ib; F4; 8B 04 25 disp32.
function Len(i: Instr): int
{
  match i
  case Mov(_) => 5
  case Cpuid => 2
  case Out(_) => 2
  case Hlt => 1
  case Load(_) => 7
}

// The virtual CPU's CPUID table: (rax, rbx, rcx, rdx) for a leaf; leaf 0 spells GenuineIntel.
function CpuidLeaf(leaf: int): (int, int, int, int)
{
  if leaf == 0 then (1, 0x756e6547, 0x6c65746e, 0x49656e69)
  else if leaf == 1 then (0x000306a9, 0, 0, 0)
  else (0, 0, 0, 0)
}

// Guest memory: the value at guest-physical address gpa.
function Mem(gpa: int): int
{
  3 * gpa + 7
}

// What instruction i does on bare metal; a halted guest does nothing.
function Native(g: G, i: Instr): G
{
  if g.halted then g
  else match i
    case Mov(v) => g.(rax := v, rip := g.rip + Len(i))
    case Cpuid =>
      var (a, b, c, d) := CpuidLeaf(g.rax);
      g.(rax := a, rbx := b, rcx := c, rdx := d, rip := g.rip + Len(i))
    case Out(port) => g.(io := g.io + [(port, g.rax)], rip := g.rip + Len(i))
    case Hlt => g.(halted := true, rip := g.rip + Len(i))
    case Load(gpa) => g.(rax := Mem(gpa), rip := g.rip + Len(i))
}

// Intel's basic exit reasons, as named in Linux's asm/vmx.h.
const EXIT_REASON_CPUID: int := 10
const EXIT_REASON_HLT: int := 12
const EXIT_REASON_IO_INSTRUCTION: int := 30
const EXIT_REASON_EPT_VIOLATION: int := 48

// A VM exit: exit reason, VM_EXIT_INSTRUCTION_LEN, exit qualification.
datatype ExitInfo = ExitInfo(reason: int, len: int, qual: int)

// In guest mode the CPU either runs the instruction or exits to the hypervisor.
datatype Outcome = Ran(next: G) | Exit(x: ExitInfo)

// The hardware: a halted guest stays put; else Mov and a mapped Load run, the rest exit.
function Hw(g: G, ept: set<int>, i: Instr): Outcome
{
  if g.halted then Ran(g)
  else match i
    case Mov(_) => Ran(Native(g, i))
    case Cpuid => Exit(ExitInfo(EXIT_REASON_CPUID, Len(i), 0))
    case Out(port) => Exit(ExitInfo(EXIT_REASON_IO_INSTRUCTION, Len(i), port))
    case Hlt => Exit(ExitInfo(EXIT_REASON_HLT, Len(i), 0))
    case Load(gpa) =>
      if gpa in ept then Ran(Native(g, i))
      else Exit(ExitInfo(EXIT_REASON_EPT_VIOLATION, Len(i), gpa))
}
// END SPEC

/* SKELETON · HandleExit
  1. The body is one match on x.reason, one case per exit reason. A case may name a const
     (case EXIT_REASON_CPUID => …); a misspelled name is a new variable that matches
     everything. The wildcard case _ => (g, ept) goes LAST.                                 R1
  2. Each case returns a pair: the guest state after the exit, and the EPT.                 R3
  3. CPUID: CpuidLeaf(g.rax) is a 4-tuple; bind its parts with a var pattern, then ONE
     update of g sets the four registers and moves rip past the instruction (x.len bytes).  R2, R3
  4. HLT and I/O: one update each, rip moved by x.len as well. Ask where OUT's port comes
     from: the exit carries it (VMX reports the port in the qualification for both
     encodings of OUT, so the handler never reads rdx for it).                              R2
  5. EPT violation: the load did not run. Map the faulting address into ept (R4) and leave
     g alone. VStep's VM entry re-executes the load, and that run moves rip.                R4
  6. Emulates: no step. The verifier unfolds VStep, Hw and Native by itself, and each of its
     ensures checks one case of your match, the EPT included.
  Checkpoints (with Equiv proved). The stub (g, ept): two errors, "a postcondition could not
  be proved on this return path", one at Emulates (related location its first ensures, the
  CPUID one) and one at Equiv. Moving rip by x.len on an EPT violation as well: the same two
  errors, Emulates's at its Load ensures. Not mapping the address (returning ept): the same.
  The port taken from g.rdx: the same two, Emulates's at its Out ensures. Emulating the load
  in the handler (rax := Mem(x.qual), rip moved by x.len, ept returned unchanged): one
  error, Emulates at its Load ensures; Equiv verifies, since the guest state is right and
  only the EPT is wrong. The wildcard case
  first, or a misspelled constant: "Warning: this branch is redundant" on cases below it
  (warnings fail the check), and the same two errors, Emulates's at the first instruction
  the match now gets wrong.
  Try a checkpoint on a copy: tools/check-file <copy>.
*/

// BEGIN SPEC
function HandleExit(g: G, ept: set<int>, x: ExitInfo): (G, set<int>)
// END SPEC
{
  match x.reason
  case EXIT_REASON_CPUID =>
    var (a, b, c, d) := CpuidLeaf(g.rax);
    (g.(rax := a, rbx := b, rcx := c, rdx := d, rip := g.rip + x.len), ept)
  case EXIT_REASON_HLT => (g.(halted := true, rip := g.rip + x.len), ept)
  case EXIT_REASON_IO_INSTRUCTION => (g.(io := g.io + [(x.qual, g.rax)], rip := g.rip + x.len), ept)  // WHY: the port is in the exit qualification
  case EXIT_REASON_EPT_VIOLATION => (g, ept + {x.qual})  // WHY: a fault; the retried load moves rip, so moving it here too skips 7 bytes; Emulates pins the mapped EPT
  case _ => (g, ept)  // WHY: last; placed first it matches every reason and the cases below are redundant
}

// BEGIN SPEC
// One instruction, virtualized: on an EPT violation, one VM entry re-executes i.
function VStep(g: G, ept: set<int>, i: Instr): (G, set<int>)
{
  match Hw(g, ept, i)
  case Ran(g1) => (g1, ept)
  case Exit(x) =>
    var (g1, ept1) := HandleExit(g, ept, x);
    if x.reason != EXIT_REASON_EPT_VIOLATION then (g1, ept1)
    else match Hw(g1, ept1, i)
      case Ran(g2) => (g2, ept1)
      case Exit(_) => (g1, ept1)
}

// A program run front to back, virtualized: the EPT carries over from step to step.
function VRun(g: G, ept: set<int>, prog: seq<Instr>): G
  decreases |prog|
{
  if |prog| == 0 then g
  else
    var (g1, ept1) := VStep(g, ept, prog[0]);
    VRun(g1, ept1, prog[1..])
}

// The same program run front to back on bare metal.
function NRun(g: G, prog: seq<Instr>): G
  decreases |prog|
{
  if |prog| == 0 then g else NRun(Native(g, prog[0]), prog[1..])
}
// END SPEC

// BEGIN SPEC
// A test of HandleExit: each instruction that exits ends, virtualized, where it ends natively,
// with the EPT unchanged, or (a load that faults) with the faulting address mapped.
lemma Emulates(g: G, ept: set<int>, port: int, gpa: int)
  ensures VStep(g, ept, Cpuid) == (Native(g, Cpuid), ept)
  ensures VStep(g, ept, Out(port)) == (Native(g, Out(port)), ept)
  ensures VStep(g, ept, Hlt) == (Native(g, Hlt), ept)
  ensures !g.halted && gpa !in ept ==>
            VStep(g, ept, Load(gpa)) == (Native(g, Load(gpa)), ept + {gpa})
{}
// END SPEC

/* SKELETON · Equiv
  1. An induction on prog: split on |prog| > 0. For the empty program both runs are g, so
     that case needs no step.                                                               R5
  2. Otherwise VRun takes one VStep on prog[0] and continues from the pair it returns. Name
     that pair's two parts.                                                                  R3
  3. One recursive call of Equiv, the induction hypothesis, on the state VRun continues
     from and prog[1..]. Which EPT? Not the one you started with: a faulting load maps a
     page. The hypothesis is about any EPT, so use the new one.                              R5
  4. That one virtualized step lands where Native(g, prog[0]) does: no step. The verifier
     unfolds VStep by itself, as in Emulates.
  Checkpoints (with HandleExit written). An empty body: one error, "a postcondition could
  not be proved on this return path", related location Equiv's ensures. The recursive call
  with the old ept instead of the new one: the same one error.
  Try a checkpoint on a copy: tools/check-file <copy>.
*/

// BEGIN SPEC
lemma {:induction false} Equiv(g: G, ept: set<int>, prog: seq<Instr>)
  decreases |prog|
  ensures VRun(g, ept, prog) == NRun(g, prog)
// END SPEC
{
  if |prog| > 0 {
    var (g1, ept1) := VStep(g, ept, prog[0]);
    Equiv(g1, ept1, prog[1..]);  // WHY: at ept1, the EPT VRun continues with; at ept the hypothesis is about another run
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. HandleExit is one match on x.reason (R1). Each case is one update of g (R2), built from
    the exit's fields and CpuidLeaf's tuple (R3), or a change to ept (R4). Equiv is an
    induction on prog whose recursive call changes the EPT argument (R5); W1 does the same on
    a loyalty card.
H2. Per exit, ask where the instruction's effect comes from: CPUID's registers from
    CpuidLeaf(g.rax), OUT's port from x.qual and its value from g.rax, and every emulated
    instruction moves rip by x.len and keeps ept. An EPT violation is a fault, not a trap:
    the instruction runs again after VM entry, so the handler only maps x.qual. Equiv's hypothesis is at the
    pair VStep returns for prog[0].
H3. case EXIT_REASON_IO_INSTRUCTION => (g.(io := g.io + [(x.qual, g.rax)], rip := g.rip + x.len), ept)
    case EXIT_REASON_EPT_VIOLATION => (g, ept + {x.qual})
    Equiv's recursive call is Equiv(g1, ept1, prog[1..]), where g1 and ept1 are the two parts
    of VStep(g, ept, prog[0]); the guard and the binding are SKELETON steps 1 and 2.
*/
