// M236 | Exit reparents orphans to init | 12-18 min | array of datatypes, modifies and old, in-place loop, frame invariant, counter invariant, whole-table predicate, processes
// GOAL
//   A kernel keeps its processes in a slot table procs: array<Slot>, and a process's PID is its
//   slot index. A slot is Free, or Used(parent, status): parent is the PID of the process's
//   parent, and status is Running or Zombie(code) (the process exited with exit code `code` and
//   its parent has not reaped it yet). INIT = 1 is the init process, which never exits.
//   IsChild(s, p): slot s holds a child of process p. procs[..] is the table's contents as a
//   sequence, and NoDangling(procs[..]) says every used slot other than INIT has a parent that is
//   an in-range used slot other than itself. CountChildren(s, p, n) is the number of slots among
//   s[0], ..., s[n-1] that hold a child of p; it is ghost, so specs and invariants may use it and
//   code may not. Write Exit(procs, p, code), Linux's exit of process p reduced to this subset
//   (forget_original_parent, then the zombie state): every child of p is reparented to INIT and
//   keeps its status; then slot p becomes Used(its old parent, Zombie(code)); every other slot is
//   unchanged; and Exit returns adopted, the number of children handed to INIT. Afterwards no
//   used slot has parent p, and NoDangling still holds. Exit is one atomic step under the kernel
//   lock: nothing else runs meanwhile. No subreapers, no ptrace, no SIGCHLD. NoDangling is weaker
//   than a real process tree, a modeling simplification: it allows parent cycles, and it says
//   nothing about INIT's own parent (in Linux the idle task, PID 0, which this table does not
//   model), so a table where INIT's parent field is p is allowed, and Exit then sets it to INIT.
//
// GUIDE
//   Entries R1–R5, W1: one per construct, each an experiment (toggle its step, see the error it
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

// The number of slots among s[0], ..., s[n - 1] that hold a child of p.
ghost function CountChildren(s: seq<Slot>, p: int, n: int): nat
  requires 0 <= n <= |s|
{
  if n == 0 then 0 else CountChildren(s, p, n - 1) + (if IsChild(s[n - 1], p) then 1 else 0)
}
// END SPEC

/* SKELETON · Exit
  1. adopted := 0, then one loop over every slot: for i := 0 to procs.Length.               R2
  2. In the body: if slot i holds a child of p (IsChild, which code may call), reparent it:
     write the cell back with parent := INIT, a datatype update, and add 1 to adopted.
     Leave other slots alone.                                                                R1
  3. Three invariants. Two are about old(procs[k]), the slot before Exit started:           R2
       the slots already visited are as the second postcondition says
         (that postcondition with procs.Length replaced by i; no k != p is needed)
       the slots not yet visited are untouched
         (forall k :: i <= k < procs.Length ==> …)
     The third is the counter: adopted == CountChildren(…, p, i), the last postcondition
     with procs.Length replaced by i. Count in old(procs[..]): the loop rewrites procs.      R5
  4. After the loop, ONE write: slot p's status becomes Zombie(code). Not before the loop:
     the loop's invariants speak about old(procs[k]) for every k, p included.               R3
  5. Nothing else. That the loop left slot p alone (p is not its own child) comes from
     NoDangling in the requires, at index p. "No used slot has parent p" and NoDangling
     afterwards follow from the invariants with no step.                                     R4, W1
  Checkpoints. Without the "untouched" invariant: two errors, "this invariant could not be
  proved to be maintained by the loop", on the "visited" invariant and on the counter
  invariant. Without the "visited" invariant: three errors, "a postcondition could not be
  proved on this return path" at procs[p] == Used(old(procs[p]).parent, Zombie(code)) and at
  the reparenting postcondition, and "source of datatype update must be constructed by 'Used'"
  at the zombie write. Without the counter invariant: one error, the postcondition
  adopted == CountChildren(old(procs[..]), p, procs.Length). The counter invariant on
  procs[..] instead of old(procs[..]): that postcondition error, and "this invariant could not
  be proved to be maintained by the loop" on the counter invariant. The zombie write before
  the loop instead of after it: one error, "this loop invariant could not be proved on entry",
  on the "untouched" invariant. Without the zombie write: one error, the postcondition
  procs[p] == Used(old(procs[p]).parent, Zombie(code)). Testing old(procs[i]) in the loop's
  if: rejected before verification, "assignment to array element is not allowed in this
  context, because the statement is in a ghost context" (and the same for the write to
  adopted).
  Try a checkpoint on a copy: tools/check-file <copy>.
*/

// BEGIN SPEC
method Exit(procs: array<Slot>, p: int, code: int) returns (adopted: nat)
  requires INIT < procs.Length
  requires 0 <= p < procs.Length && p != INIT
  requires procs[p].Used? && procs[p].status.Running?
  requires procs[INIT].Used? && procs[INIT].status.Running?
  requires NoDangling(procs[..])
  modifies procs
  ensures procs[p] == Used(old(procs[p]).parent, Zombie(code))
  ensures forall c :: 0 <= c < procs.Length && c != p ==>
    if IsChild(old(procs[c]), p) then procs[c] == Used(INIT, old(procs[c]).status)
    else procs[c] == old(procs[c])
  ensures forall c :: 0 <= c < procs.Length ==> !IsChild(procs[c], p)
  ensures NoDangling(procs[..])
  ensures adopted == CountChildren(old(procs[..]), p, procs.Length)
// END SPEC
{
  adopted := 0;
  for i := 0 to procs.Length
    invariant forall k :: 0 <= k < i ==>
      if IsChild(old(procs[k]), p) then procs[k] == Used(INIT, old(procs[k]).status)
      else procs[k] == old(procs[k])
    invariant forall k :: i <= k < procs.Length ==> procs[k] == old(procs[k])  // WHY: the loop writes procs, so unvisited cells are forgotten without it
    invariant adopted == CountChildren(old(procs[..]), p, i)  // WHY: count in old(procs[..]); procs[..] changes as the loop rewrites it
  {
    if IsChild(procs[i], p) {
      procs[i] := procs[i].(parent := INIT);
      adopted := adopted + 1;
    }
  }
  procs[p] := procs[p].(status := Zombie(code));  // WHY: after the loop; written first, it breaks "untouched" at k == p on entry
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. One pass over the table rewrites the children of p in place (R1, R2) and counts them (R5),
    and the zombie write comes after the loop (R3). NoDangling in the requires already says p is
    not its own child (R4). W1 is the reparenting part on wiki pages; R5 is the counter.
H2. The loop needs three invariants (R2, R5): visited slots are as the reparenting
    postcondition says, unvisited slots are untouched (both about old(procs[k])), and adopted
    counts the children of p among old slots 0..i-1. The body is
    if IsChild(procs[i], p) { procs[i] := procs[i].(parent := INIT); adopted := adopted + 1; }
    and after the loop: procs[p] := procs[p].(status := Zombie(code));
H3. invariant forall k :: 0 <= k < i ==>
      if IsChild(old(procs[k]), p) then procs[k] == Used(INIT, old(procs[k]).status)
      else procs[k] == old(procs[k])
    invariant forall k :: i <= k < procs.Length ==> procs[k] == old(procs[k])
    invariant adopted == CountChildren(old(procs[..]), p, i)
*/
