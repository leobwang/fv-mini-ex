// E137 | Zombie children of a process | 1-2 min | set comprehension, discriminator .C?, datatype destructor, ghost function, process table
// GOAL
//   A kernel's process table is a sequence of slots s: seq<Slot>, and the index of a slot is a
//   process ID (PID): s[c] describes process c. A slot is Free, or Used(parent, status) by a
//   process whose parent has PID parent. Its status is Running, or Zombie(code): the process has
//   exited with exit code code, but its parent has not collected it with wait() yet, so its slot
//   stays Used. Write the body of ZombieChildren(s, p): the set of PIDs c whose slot is Used, whose
//   parent is p and whose status is Zombie. These are exactly the children that wait() by
//   process p may reap now. The ensures says this, member by member.
//
// GUIDE
//   Entries R1–R2: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The function below has a SKELETON: the order in which those entries are used.

// BEGIN SPEC
datatype Status = Running | Zombie(code: int)
datatype Slot = Free | Used(parent: int, status: Status)
// END SPEC

/* SKELETON · ZombieChildren
  1. The body is one set comprehension over the slot indices c. Its first condition is the
     range of c, the valid PIDs: it bounds c and makes s[c] a valid index.                   R1
  2. Then the three tests on s[c], joined with &&: the slot is in use, its parent is p, its
     status is a zombie. Test the constructor before you read a field of it.               R2
  Checkpoints (try each on a copy, with tools/check-file <copy>). The stub {}: "a postcondition
  could not be proved on this return path", related location the ensures. Without the range:
  rejected before verification, "the result of a set comprehension must be finite, but Dafny's
  heuristics can't figure out how to produce a bounded set of values for 'c'". The parent test
  before the in-use test: "destructor 'parent' can only be applied to datatype values
  constructed by 'Used'". Without the zombie test: the postcondition error again.
*/

// BEGIN SPEC
ghost function ZombieChildren(s: seq<Slot>, p: int): (r: set<int>)
  ensures forall c :: c in r <==> (0 <= c < |s| && s[c].Used? && s[c].parent == p && s[c].status.Zombie?)
// END SPEC
{
  set c | 0 <= c < |s| && s[c].Used? && s[c].parent == p && s[c].status.Zombie?
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The answer is a set of indices of s, picked by a condition: one set comprehension (R1),
    like W1's borderline papers.
H2. set c | <range of c> && <tests on s[c]>. The range comes first (R1), and in the tests
    s[c].Used? comes before s[c].parent and s[c].status (R2).
H3. set c | 0 <= c < |s| && s[c].Used? && …, and after it the parent test and the
    discriminator Zombie? of s[c].status.
*/
