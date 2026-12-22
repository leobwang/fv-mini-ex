// M237 | waitpid(-1, WNOHANG) on a slot table | 10-15 min | result datatype, early return, search loop, flag invariant, set comprehension, modifies and old, processes
// GOAL
//   A kernel keeps its processes in a slot table procs: array<Slot>, and a process's PID is its
//   slot index. A slot is Free, or Used(parent, status): parent is the PID of the process's
//   parent, and status is Running or Zombie(code) (the process exited with exit code `code` and
//   its parent has not reaped it yet). INIT = 1 is the init process, which never exits.
//   IsChild(s, p): slot s holds a child of process p. procs[..] is the table's contents as a
//   sequence, and old(procs[..]) its contents when WaitAny started. ZombieChildren(s, p) is the
//   set of PIDs of p's zombie children. NoDangling(s): every used slot other than INIT has a
//   parent that is an in-range used slot other than itself. ZombiesChildless(s): no used slot
//   other than INIT has a zombie parent (exit hands a process's children to INIT before the
//   process becomes a zombie). Write WaitAny(procs, p), Linux's waitpid(-1, &status, WNOHANG)
//   by process p reduced to this subset (any child, never block). The caller p is a used,
//   running slot, and INIT is running too. If p has a zombie child, it reaps the one with the
//   lowest PID c: slot c becomes Free, every other slot is unchanged, and the result is
//   Reaped(c, its exit code). If p has children but no zombie child, the result is WouldBlock
//   (Linux returns 0). If p has no child at all, the result is NoChild (Linux fails with the
//   error code ECHILD, "no child processes"). In the last two cases the table is unchanged.
//   NoDangling and ZombiesChildless hold before and after. WaitAny is one atomic step under
//   the kernel lock: nothing else runs meanwhile. Left out: waiting on a process group (a pid
//   argument of 0 or below -1), reporting stopped or resumed children (the WUNTRACED and
//   WCONTINUED flags), ptrace (a debugger attached to a process), and SIGCHLD (the signal that
//   tells a parent a child changed state). Linux scans its own children list, and "lowest
//   PID" pins one choice. NoDangling and ZombiesChildless say nothing about INIT's own parent,
//   a modeling artifact (Linux's init has the idle task, PID 0, as parent, which this table
//   does not model).
//
// GUIDE
//   Entries R1–R4, W1: one per construct, each an experiment (toggle its step, see the error it
//   fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method below has a SKELETON: the order in which those entries are used.

// BEGIN SPEC
const INIT: int := 1

datatype Status = Running | Zombie(code: int)
datatype Slot = Free | Used(parent: int, status: Status)

// Slot s holds a child of process p.
predicate IsChild(s: Slot, p: int)
{
  s.Used? && s.parent == p
}

// Every used slot other than INIT has a parent: an in-range used slot other than itself.
ghost predicate NoDangling(s: seq<Slot>)
{
  forall c :: 0 <= c < |s| && c != INIT && s[c].Used? ==>
    0 <= s[c].parent < |s| && s[c].parent != c && s[s[c].parent].Used?
}

// No used slot other than INIT is the child of a zombie: exit handed a zombie's children to INIT.
ghost predicate ZombiesChildless(s: seq<Slot>)
{
  forall c, q :: 0 <= c < |s| && c != INIT && 0 <= q < |s| && IsChild(s[c], q) && s[q].Used? ==>
    s[q].status.Running?
}

// The PIDs of the zombie children of p: the children that wait() may reap now.
ghost function ZombieChildren(s: seq<Slot>, p: int): set<int>
{
  set c | 0 <= c < |s| && IsChild(s[c], p) && s[c].status.Zombie?
}

// What waitpid(-1, WNOHANG) returns.
datatype WaitResult = Reaped(pid: int, code: int) | WouldBlock | NoChild
// END SPEC

/* SKELETON · WaitAny
  1. A flag hasChild := false, then one scan of the table: for i := 0 to procs.Length.      R2
  2. In the body, only slots that hold a child of p matter (IsChild, which code may call).
     A zombie child: reap it at once. Read its exit code into a local first, then write
     Free into the slot, then return Reaped. The first zombie child found is the lowest.     R4, R1
     A running child: set hasChild, and keep scanning. Do not return WouldBlock here: a
     zombie child may still come later in the table.                                         R3
  3. Two invariants, both about slots 0..i-1, the part already scanned:
       no child of p there is a zombie
         (forall k :: 0 <= k < i && … ==> …; at i = procs.Length it gives the empty
         ZombieChildren, and at a return it says the reaped slot is the lowest)              R2
       hasChild tells whether a child of p is there. WouldBlock needs one direction of
         that, NoChild the other, so the invariant must give both                            R3
     No invariant about the table being unchanged: the loop's only write is followed by
     return, so the loop never forgets procs.                                                R4
  4. After the loop: WouldBlock if hasChild, else NoChild.                                    R1
  5. No step for the rest. The comprehension's membership, set equality with {}, and
     NoDangling and ZombiesChildless afterwards follow from the invariants and the requires.
  Checkpoints. Without the "no zombie child" invariant: two errors, "a postcondition could
  not be proved on this return path", at ZombieChildren(old(procs[..]), p) == {} (the end
  of the method) and at the lowest-PID clause (the return Reaped line). Without the hasChild
  invariant: two errors of the same kind at the end of the method, at the exists clause of
  WouldBlock and at the forall clause of NoChild. Returning WouldBlock at the first running
  child: one error, the same kind at that return, at ZombieChildren(old(procs[..]), p) == {}.
  Reading the exit code after the write of Free: "destructor 'status' can only be applied to
  datatype values constructed by 'Used'". Without the write of Free: one postcondition error,
  at procs[r.pid] == Free.
  Try a checkpoint on a copy: tools/check-file <copy>.
*/

// BEGIN SPEC
method WaitAny(procs: array<Slot>, p: int) returns (r: WaitResult)
  requires INIT < procs.Length
  requires 0 <= p < procs.Length && procs[p].Used? && procs[p].status.Running?
  requires procs[INIT].Used? && procs[INIT].status.Running?
  requires NoDangling(procs[..]) && ZombiesChildless(procs[..])
  modifies procs
  ensures r.Reaped? ==> (
    r.pid in ZombieChildren(old(procs[..]), p) &&
    (forall c :: c in ZombieChildren(old(procs[..]), p) ==> r.pid <= c) &&
    old(procs[r.pid]) == Used(p, Zombie(r.code)) &&
    procs[r.pid] == Free &&
    forall k :: 0 <= k < procs.Length && k != r.pid ==> procs[k] == old(procs[k]))
  ensures r.WouldBlock? ==> (
    (exists c :: 0 <= c < procs.Length && IsChild(old(procs[c]), p)) &&
    ZombieChildren(old(procs[..]), p) == {} &&
    procs[..] == old(procs[..]))
  ensures r.NoChild? ==> (
    (forall c :: 0 <= c < procs.Length ==> !IsChild(old(procs[c]), p)) &&
    procs[..] == old(procs[..]))
  ensures NoDangling(procs[..]) && ZombiesChildless(procs[..])
// END SPEC
{
  var hasChild := false;
  for i := 0 to procs.Length
    invariant hasChild <==> exists k :: 0 <= k < i && IsChild(procs[k], p)  // WHY: ==> gives WouldBlock its child, <== gives NoChild its forall
    invariant forall k :: 0 <= k < i && IsChild(procs[k], p) ==> procs[k].status.Running?
  {
    if IsChild(procs[i], p) {
      if procs[i].status.Zombie? {
        var code := procs[i].status.code;  // WHY: before the write; code cannot use old(), and a Free slot has no status
        procs[i] := Free;
        return Reaped(i, code);  // WHY: the only write is followed by return, so the loop never forgets procs
      }
      hasChild := true;  // WHY: no return WouldBlock here; a zombie child may come later
    }
  }
  if hasChild {
    r := WouldBlock;
  } else {
    r := NoChild;
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. One scan of the table (R2) that returns at the first zombie child of p (R4), and decides
    between WouldBlock and NoChild only after the loop (R1). hasChild is R3's flag. W1 is a
    scan of another shape: it carries its answer to the end instead of returning early.
H2. Two invariants: no child of p among slots 0..i-1 is a zombie (R2), and hasChild is true
    exactly when a child of p is among slots 0..i-1 (R3). The body is
    if IsChild(procs[i], p) { if procs[i].status.Zombie? { …reap… } hasChild := true; }
    and reaping is: read the code, write Free, return.
H3. invariant hasChild <==> exists k :: 0 <= k < i && IsChild(procs[k], p)
    invariant forall k :: 0 <= k < i && IsChild(procs[k], p) ==> procs[k].status.Running?
    reap: var code := procs[i].status.code; procs[i] := Free; return Reaped(i, code);
*/
