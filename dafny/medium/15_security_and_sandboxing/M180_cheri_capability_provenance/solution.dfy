// M180 | CHERI capabilities cannot be forged | 8-12 min | machine-state invariant, generalized start state, induction over a program, lemma measure
// GOAL
//   CHERI hardware replaces pointers by capabilities Cap(tag, base, top, addr, perms): addr is
//   where it points, [base, top) the addresses it may access, perms the operations it allows,
//   and tag the hardware bit that marks a valid capability (an untagged one grants nothing,
//   whatever its other fields say). Named subset: CHERI ISAv9 with no compressed bounds, no
//   sealing or otypes, no Global/Local perms. A Machine has registers regs (Init gives NRegs = 4)
//   and memory mem from addresses to capability-sized words, each with its own tag bit.
//   Exec(m, i) runs one instruction; cd is its destination register, cs its source register,
//   cb the register that authorizes a store or load. CSetBounds narrows to [addr, addr + len)
//   and keeps the tag only if that range lies inside the old one; CAndPerm intersects perms
//   with a mask; CIncOffset moves addr; CClearTag clears the tag; StoreData writes any bits with
//   the tag clear; StoreCap stores a register, tag included; LoadCap loads a word, tag included.
//   A store or load needs cb to CanUse the permission: tagged, holding it, addr in [base, top).
//   An instruction that fails its check, or names a register past the last, does nothing. (The
//   checks limit which addresses a program reaches, not what it can forge; this subset has no
//   plain data load, so PLoad is unused.) Run(m, prog) runs prog front to back. Init(root)
//   boots with root in every register and memory empty. Within(c, root): c's range and perms
//   lie inside root's. Safe(m, root): every tagged capability in a register or in memory is
//   Within root.
//   Prove Provenance: Safe holds after ANY program run from Init(root). The attacker writes the
//   program: any instructions, register numbers, lengths, offsets, masks and stored bits.
//   All spec functions are ghost; you will write a lemma of your own.
//
// GUIDE
//   Entries R1–R4: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The lemma below has a SKELETON: the order in which those entries are used.

/* SKELETON · Provenance
  Write one lemma of your own after Provenance's body (Dafny ignores declaration order), then
  prove Provenance with one call.
  1. Generalize the start. Provenance is about runs from Init(root) only, so it is not its own
     induction hypothesis: Run does prog[0] first, and the rest of prog then runs from the
     state after it, which is not Init(root). State a lemma about runs from ANY machine m that
     is already Safe: the invariant goes in its requires, and its ensures is Safe after the
     run.                                                                                     R1
  2. Prove it by induction on prog, in the same shape as Run: when prog is not empty, call the
     lemma on the state after the first instruction and the rest of the program. The call's
     precondition, "one instruction keeps Safe", needs no step: the verifier splits Exec's
     seven cases by itself.                                                                   R2
     If the machine argument comes before the program, the default measure (the parameters in
     order) is not smaller at the call: give the lemma a measure on the program.              R3
  3. Provenance: call your lemma at the boot state. Safe holds there with no step.            R4
  Your lemma may omit {:induction false}. Dafny then supplies its hypothesis itself once the
  lemma terminates (with a measure, or with the program first), and the recursive call becomes
  optional; writing it out (with the attribute) shows what the induction uses.
  Checkpoints. An empty Provenance body, or one that recurses on prog[1..] instead: two
  errors "a postcondition could not be proved on this return path", with the related
  locations on Safe's register clause and its memory clause. With the lemma marked
  {:induction false} (see Traps): without its recursive call, or with the call made from m
  instead of the state after prog[0], or without its requires, the same two errors on the
  lemma's ensures. With the machine first and no measure: "cannot prove termination; try
  supplying a decreases clause", at the recursive call.
*/

// BEGIN SPEC
datatype Perm = PLoad | PStore | PLoadCap | PStoreCap

datatype Cap = Cap(tag: bool, base: int, top: int, addr: int, perms: set<Perm>)

datatype Machine = Machine(regs: seq<Cap>, mem: map<int, Cap>)

datatype Instr =
  | CSetBounds(cd: nat, cs: nat, len: nat)
  | CAndPerm(cd: nat, cs: nat, mask: set<Perm>)
  | CIncOffset(cd: nat, cs: nat, off: int)
  | CClearTag(cd: nat, cs: nat)
  | StoreData(cb: nat, bits: Cap)
  | StoreCap(cb: nat, cs: nat)
  | LoadCap(cd: nat, cb: nat)

const NRegs: nat := 4

ghost predicate CanUse(auth: Cap, p: Perm)
{
  auth.tag && p in auth.perms && auth.base <= auth.addr < auth.top
}

ghost function Exec(m: Machine, i: Instr): Machine
{
  match i
  case CSetBounds(cd, cs, len) =>
    if cd < |m.regs| && cs < |m.regs| then
      var c := m.regs[cs];
      var inside := c.base <= c.addr && c.addr + len <= c.top;
      m.(regs := m.regs[cd := c.(tag := c.tag && inside, base := c.addr, top := c.addr + len)])
    else m
  case CAndPerm(cd, cs, mask) =>
    if cd < |m.regs| && cs < |m.regs| then
      m.(regs := m.regs[cd := m.regs[cs].(perms := m.regs[cs].perms * mask)])
    else m
  case CIncOffset(cd, cs, off) =>
    if cd < |m.regs| && cs < |m.regs| then
      m.(regs := m.regs[cd := m.regs[cs].(addr := m.regs[cs].addr + off)])
    else m
  case CClearTag(cd, cs) =>
    if cd < |m.regs| && cs < |m.regs| then
      m.(regs := m.regs[cd := m.regs[cs].(tag := false)])
    else m
  case StoreData(cb, bits) =>
    if cb < |m.regs| && CanUse(m.regs[cb], PStore) then
      m.(mem := m.mem[m.regs[cb].addr := bits.(tag := false)])
    else m
  case StoreCap(cb, cs) =>
    if cb < |m.regs| && cs < |m.regs| && CanUse(m.regs[cb], PStoreCap) then
      m.(mem := m.mem[m.regs[cb].addr := m.regs[cs]])
    else m
  case LoadCap(cd, cb) =>
    if cd < |m.regs| && cb < |m.regs| && CanUse(m.regs[cb], PLoadCap) then
      var a := m.regs[cb].addr;
      m.(regs := m.regs[cd := if a in m.mem then m.mem[a] else Cap(false, 0, 0, 0, {})])
    else m
}

ghost function Run(m: Machine, prog: seq<Instr>): Machine
  decreases |prog|
{
  if |prog| == 0 then m else Run(Exec(m, prog[0]), prog[1..])
}

ghost function Init(root: Cap): Machine
{
  Machine(seq(NRegs, _ => root), map[])
}

ghost predicate Within(c: Cap, root: Cap)
{
  root.base <= c.base && c.top <= root.top && c.perms <= root.perms
}

ghost predicate Safe(m: Machine, root: Cap)
{
  && (forall r :: 0 <= r < |m.regs| && m.regs[r].tag ==> Within(m.regs[r], root))
  && (forall a :: a in m.mem && m.mem[a].tag ==> Within(m.mem[a], root))
}

lemma Provenance(root: Cap, prog: seq<Instr>)
  ensures Safe(Run(Init(root), prog), root)
// END SPEC
{
  RunSafe(Init(root), prog, root);
}

lemma {:induction false} RunSafe(m: Machine, prog: seq<Instr>, root: Cap)
  requires Safe(m, root)
  ensures Safe(Run(m, prog), root)
  decreases |prog|
{
  if |prog| > 0 {
    RunSafe(Exec(m, prog[0]), prog[1..], root);  // WHY: the rest of prog runs from the state after prog[0], not from Init
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Provenance on prog[1..] talks about a run from Init(root) again, but the rest of prog runs
    from Exec(Init(root), prog[0]). Prove a lemma about runs from any Safe machine (R1, W1).
H2. The lemma: requires Safe(m, root), ensures Safe(Run(m, prog), root), decreases |prog|; when
    |prog| > 0, one recursive call from the next state (R2, R3). Provenance calls it at
    Init(root) (R4, W2). Safe is already inductive: no step lemma for Exec is needed.
H3. lemma {:induction false} RunSafe(m: Machine, prog: seq<Instr>, root: Cap)
      requires Safe(m, root)  ensures Safe(Run(m, prog), root)  decreases |prog|
    { if |prog| > 0 { RunSafe(Exec(m, prog[0]), prog[1..], root); } }
    Provenance: RunSafe(Init(root), prog, root);
*/
