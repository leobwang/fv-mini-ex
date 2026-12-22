// E140 | Untouched blocks survive a crash | 2-3 min | seq induction, {:induction false}, decreases, lemma call on a prefix, crash model, file systems
// GOAL
//   A disk d: Disk is a sequence of blocks; block a (0 <= a < |d|) holds the int d[a]. A write
//   Write(addr, val) overwrites block addr with val. An operation is a planned sequence ws of
//   writes; InBounds(d, ws) says every write addresses a block of d. Apply(d, ws) performs the
//   writes in order, front to back. Crash model: each write is atomic and writes reach the disk
//   in program order, so a crash after k writes (0 <= k <= |ws|) leaves exactly
//   Crash(d, ws, k) = Apply(d, ws[..k]). Prove Untouched: a block a that no write of ws
//   addresses keeps its contents, Apply(d, ws)[a] == d[a]. Then prove CrashUntouched: the same
//   holds at every crash point k. Untouched carries {:induction false}, which turns off Dafny's
//   automatic induction: without it, Dafny would supply the induction hypothesis itself.
//
// GUIDE
//   Entries R1–R3: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each lemma below has a SKELETON: the order in which those entries are used.

// BEGIN SPEC
type Blk = int
type Disk = seq<Blk>
datatype Write = Write(addr: nat, val: Blk)

ghost predicate InBounds(d: Disk, ws: seq<Write>) {
  forall i: nat :: i < |ws| ==> ws[i].addr < |d|
}

function Apply(d: Disk, ws: seq<Write>): Disk
  requires InBounds(d, ws)
  ensures |Apply(d, ws)| == |d|
  decreases ws
{
  if |ws| == 0 then d else Apply(d[ws[0].addr := ws[0].val], ws[1..])
}

function Crash(d: Disk, ws: seq<Write>, k: nat): Disk
  requires InBounds(d, ws) && k <= |ws|
{
  Apply(d, ws[..k])
}
// END SPEC

/* SKELETON · Untouched
  1. Induction on ws, the plan that Apply peels from the front: split on |ws| > 0. The base
     case (no writes: Apply(d, ws) is d) needs no step.                                     R1
  2. |ws| > 0: Apply(d, ws) unfolds by itself to Apply of the disk after the first write,
     with the rest of the plan ws[1..]. Call Untouched on that disk, ws[1..] and the same a:
     the induction hypothesis. Its preconditions hold by themselves (ws[1..] still avoids
     a), and the first write does not touch block a.                                    R1, W1
  3. In that call the disk argument is a new disk, not a smaller one, so Dafny's default
     termination measure (the parameters in order, d first) fails. Add a decreases clause
     on the plan, on its own line after `// END SPEC` and before the body, as Apply has.  R2
  Checkpoints (try them on a copy with tools/check-file <copy>). The stub { }: "a
  postcondition could not be proved on this return path", related location the ensures.
  Steps 1-2 without step 3: one error, "cannot prove termination; try supplying a decreases
  clause", at the recursive call. Steps 1 and 3 without the call: the postcondition error,
  at the `if`. The call outside the if: "index out of range" at ws[0].
*/

// BEGIN SPEC
lemma {:induction false} Untouched(d: Disk, ws: seq<Write>, a: nat)
  requires InBounds(d, ws) && a < |d|
  requires forall i: nat :: i < |ws| ==> ws[i].addr != a
  ensures Apply(d, ws)[a] == d[a]
// END SPEC
  decreases ws
{
  if |ws| > 0 {
    Untouched(d[ws[0].addr := ws[0].val], ws[1..], a);
  }
}

/* SKELETON · CrashUntouched
  1. Crash(d, ws, k) is not recursive, so it unfolds by itself to Apply(d, ws[..k]).        R3
  2. One lemma call: Untouched on the prefix ws[..k] that reached the disk, with the same d
     and a. Its preconditions hold by themselves: every write of the prefix is a write of
     ws.                                                                                    R3
  Checkpoints. The stub { }: "a postcondition could not be proved on this return path",
  related location the ensures. Untouched called on all of ws instead of the prefix: the
  same error (that call is about the disk after every write, not after k of them).
*/

// BEGIN SPEC
lemma CrashUntouched(d: Disk, ws: seq<Write>, a: nat, k: nat)
  requires InBounds(d, ws) && a < |d| && k <= |ws|
  requires forall i: nat :: i < |ws| ==> ws[i].addr != a
  ensures Crash(d, ws, k)[a] == d[a]
// END SPEC
{
  Untouched(d, ws[..k], a);
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Untouched is an induction on the write plan ws (R1, W1). Because the disk argument
    changes in the recursive call, Dafny asks for a termination measure (R2).
    CrashUntouched is a single call of Untouched (R3).
H2. Untouched: if |ws| > 0, call Untouched on the disk after the first write and on ws[1..];
    add a decreases clause on ws after `// END SPEC`. CrashUntouched: call Untouched on the
    prefix of ws that reached the disk.
H3. Untouched:  decreases ws  then  if |ws| > 0 { Untouched(d[ws[0].addr := ws[0].val], ws[1..], a); }
    CrashUntouched: Untouched with ws[..k] in place of ws.
*/
