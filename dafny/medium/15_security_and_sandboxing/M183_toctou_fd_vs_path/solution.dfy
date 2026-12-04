// M183 | TOCTOU: check the fd, not the path | 10-15 min | frozen inductive invariant, induction over a schedule, attacker model, counterexample witness, stepping-stone asserts, datatype update, sandbox
// GOAL
//   A time-of-check-to-time-of-use (TOCTOU) race. A privileged victim writes the file named
//   Target for the user Uid, but only after checking that Uid owns it. Target and Uid are
//   constants with no given value, so a proof about them holds for every name and every uid.
//   A state St has: names, the directory, mapping a file name to an inode (a file's identity);
//   owner, mapping an inode to its owner's uid (an inode EXISTS when it is in owner's domain);
//   written, the inodes the victim has written; and the victim's program counter pc and open
//   file fd (an inode). Two victims, each a frozen step function. FdStep opens Target
//   (fd := names[Target]), checks the OPEN FILE with fstat (abort unless owner[fd] == Uid),
//   then writes fd. PathStep checks the NAME with access() (abort unless
//   owner[names[Target]] == Uid), then writes whatever inode names[Target] is at that moment.
//   The attacker owns the directory. Its one move, Rebind(name, ino), points any name at any
//   existing inode, as a rename(2) over the name would (for an ino that does not exist it does
//   nothing). It cannot chown (owner never changes; _POSIX_CHOWN_RESTRICTED), write, or touch
//   pc and fd. A schedule is ANY sequence of events, each Victim (one victim step) or a Rebind;
//   Run(s, sched, p) runs it front to back with victim p. Init(s): pc is Start and nothing is
//   written yet. Safe(s): every written inode is owned by Uid. Inv (frozen) is Safe plus "at
//   pc == Checked, fd is owned by Uid".
//   Prove FdRun: from every Inv state, the fd victim is Safe after every schedule. It carries
//   {:induction false}: Dafny's own induction would prove it with an empty body, so with it off
//   the only induction hypothesis is the recursive call you write. Prove FdSafe: from every
//   Init state, the fd victim is Safe after every schedule. The three state-machine
//   obligations Init ==> Inv, Inv && Next ==> Inv' and Inv ==> Safe get no lemma of their own:
//   the verifier proves each by itself where your calls and FdRun's base case need it. Prove
//   PathRace: some Init state and schedule make the path victim unsafe. All spec functions are
//   ghost.
//
// GUIDE
//   Entries R1–R5: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The three lemmas below have SKELETONs: the order in which those entries are used.

// BEGIN SPEC
datatype Pc = Start | Opened | Checked | Done | Aborted

datatype St = St(names: map<string, nat>, owner: map<nat, nat>, written: set<nat>, pc: Pc, fd: nat)

datatype Ev = Victim | Rebind(name: string, ino: nat)

datatype Prog = ByFd | ByPath

const Target: string
const Uid: nat

// open(Target); fstat(fd) and abort unless Uid owns it; write(fd)
ghost function FdStep(s: St): St
{
  match s.pc
  case Start =>
    if Target in s.names then s.(fd := s.names[Target], pc := Opened) else s.(pc := Aborted)
  case Opened =>
    if s.fd in s.owner && s.owner[s.fd] == Uid then s.(pc := Checked) else s.(pc := Aborted)
  case Checked => s.(written := s.written + {s.fd}, pc := Done)
  case Done => s
  case Aborted => s
}

// access(Target) and abort unless Uid owns it; open(Target) and write
ghost function PathStep(s: St): St
{
  match s.pc
  case Start =>
    if Target in s.names && s.names[Target] in s.owner && s.owner[s.names[Target]] == Uid
    then s.(pc := Checked) else s.(pc := Aborted)
  case Checked =>
    if Target in s.names then s.(written := s.written + {s.names[Target]}, pc := Done)
    else s.(pc := Aborted)
  case _ => s
}

ghost function Next(s: St, e: Ev, p: Prog): St
{
  match e
  case Victim => if p == ByFd then FdStep(s) else PathStep(s)
  case Rebind(name, ino) => if ino in s.owner then s.(names := s.names[name := ino]) else s
}

ghost function Run(s: St, sched: seq<Ev>, p: Prog): St
  decreases |sched|
{
  if |sched| == 0 then s else Run(Next(s, sched[0], p), sched[1..], p)
}

ghost predicate Init(s: St)
{
  s.pc == Start && s.written == {}
}

ghost predicate Safe(s: St)
{
  forall i :: i in s.written ==> i in s.owner && s.owner[i] == Uid
}

ghost predicate Inv(s: St)
{
  && Safe(s)
  && (s.pc == Checked ==> s.fd in s.owner && s.owner[s.fd] == Uid)
}
// END SPEC

/* SKELETON · FdRun
  The shape is M180's run induction. The requires, the ensures and the measure are given;
  what is new is that the requires is the inductive invariant Inv, not the safety property.
  1. Read the requires. Safe alone says nothing about fd, so from a Safe state at Checked the
     write could break it. Inv adds the fd fact, and with it one step keeps Inv
     (Inv && Next ==> Inv'): the verifier checks that by itself, splitting Next's cases.
     Nothing to write for this step.                                                         R1
  2. Induction on the schedule, in the shape of Run: when it is not empty, one recursive call
     at the state after the first event, on the rest of the schedule. That call's
     precondition is step 1's fact. When the schedule is empty, Run is s itself and
     Inv ==> Safe ends the proof with no step.                                               R2
  Checkpoints. Empty body: "a postcondition could not be proved on this return path", with the
  related location ("this proposition could not be proved") at Safe's forall. The recursive
  call made from s instead of the state after sched[0]: the same postcondition error, at the
  if. On a scratch copy (the clauses are frozen): requires Safe(s) instead of Inv(s) gives "a
  precondition for this call could not be proved" at the recursive call, again with Safe's
  forall as related location; without the decreases, "cannot prove termination; try supplying
  a decreases clause" at the recursive call (the default measure starts with the state, and
  the state after one event is not smaller than s).
*/

// BEGIN SPEC
lemma {:induction false} FdRun(s: St, sched: seq<Ev>)
  requires Inv(s)
  ensures Safe(Run(s, sched, ByFd))
  decreases |sched|
// END SPEC
{
  if |sched| > 0 {
    FdRun(Next(s, sched[0], ByFd), sched[1..]);  // WHY: the rest of the schedule runs from the state after sched[0], and one step keeps Inv
  }
}

/* SKELETON · FdSafe
  1. One call: FdRun at s, on the whole schedule. Init ==> Inv is that call's precondition,
     and the verifier proves it with no step (Init fixes pc to Start and written to {}).
     FdRun's ensures at s is FdSafe's ensures.                                               R3
  Checkpoints. Empty body: "a postcondition could not be proved on this return path", with the
  related location at Safe's forall. FdSafe calling itself on sched[1..] instead: the same
  error (that call is about a run from s again, while the rest of the schedule runs from the
  state after sched[0]).
*/

// BEGIN SPEC
lemma FdSafe(s: St, sched: seq<Ev>)
  requires Init(s)
  ensures Safe(Run(s, sched, ByFd))
// END SPEC
{
  FdRun(s, sched);
}
/* SKELETON · PathRace
  1. Pick the attack. The start state: Target names an inode that Uid owns, and a second inode
     exists whose owner is sure to differ from Uid. Uid has no given value, so a fixed number
     such as 0 might equal it: write the owner in terms of Uid. The schedule: the attacker
     moves after the check and before the use.                                              W2
  2. Name every state the run passes through with a var: the start, then one per event, each
     a datatype update of the one before (s.(pc := Checked)).                                R4
  3. Run unfolds by itself only one event at a time here (the state holds maps with the
     unknown key Target). Assert, from the LAST event back to the first, that Run from each
     state on the events still to come equals the final state.                              R4
  4. The last of those asserts names Run at your start state and schedule: that term is the
     witness the exists needs, so nothing more is asked.                                     R5
  Checkpoints. Empty body: "a postcondition could not be proved on this return path" on the
  exists; the same without the last assert, which names the witness. Only that last assert
  (no stepping stones): "assertion might not hold" on it; one stepping stone left out: the
  same error on the assert after it. The second inode owned by 0: the postcondition error
  (Uid may be 0).
*/

// BEGIN SPEC
lemma PathRace()
  ensures exists s: St, sched: seq<Ev> :: Init(s) && !Safe(Run(s, sched, ByPath))
// END SPEC
{
  var s0 := St(map[Target := 1], map[1 := Uid, 2 := Uid + 1], {}, Start, 0);
  var s1 := s0.(pc := Checked);                  // access(): Uid owns inode 1
  var s2 := s1.(names := map[Target := 2]);      // the attacker rebinds Target to inode 2
  var s3 := s2.(written := {2}, pc := Done);     // the write lands on inode 2
  assert Run(s2, [Victim], ByPath) == s3;
  assert Run(s1, [Rebind(Target, 2), Victim], ByPath) == s3;
  assert Run(s0, [Victim, Rebind(Target, 2), Victim], ByPath) == s3;
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. FdRun is M180's run induction: the rest of the schedule runs from the state after
    sched[0], so that is where the recursive call starts (R2, W1). FdSafe is one call to it
    (R3). For PathRace, the attacker Rebinds Target between access() and the write.
H2. FdRun: when |sched| > 0, one recursive call from Next(s, sched[0], ByFd) on sched[1..]
    (R2). FdSafe: FdRun at s (R3). PathRace: states s0..s3 for the schedule
    [Victim, Rebind(Target, 2), Victim] and three asserts about Run, the last event first
    (R4, R5, W2).
H3. FdRun:  if |sched| > 0 { FdRun(Next(s, sched[0], ByFd), sched[1..]); }
    FdSafe: FdRun(s, sched);
    PathRace: var s0 := St(map[Target := 1], map[1 := Uid, 2 := Uid + 1], {}, Start, 0);
      s1 := s0.(pc := Checked); s2 := s1.(names := map[Target := 2]);
      s3 := s2.(written := {2}, pc := Done);
      assert Run(s2, [Victim], ByPath) == s3;  then from s1 on [Rebind(Target, 2), Victim],
      then from s0 on [Victim, Rebind(Target, 2), Victim].
*/
