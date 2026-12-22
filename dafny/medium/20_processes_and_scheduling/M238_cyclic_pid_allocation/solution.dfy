// M238 | Cyclic PID allocation | 12-18 min | array of bools, early return, wraparound index, scan-position invariant, modifies and old, processes
// GOAL
//   A kernel names each process by a PID (process ID). The PID bitmap used: array<bool> says
//   which PIDs are taken (used[p] for PID p), and n = used.Length is pid_max: the PIDs are
//   0, ..., n-1. Linux hands PIDs out cyclically, so that a PID that just died is not reused at
//   once: the search starts after last, the PID handed out last (RESERVED <= last < n), tries
//   last + 1, ..., n-1, then wraps to RESERVED, ..., last. PIDs below RESERVED = 2 (a small
//   stand-in for Linux's RESERVED_PIDS = 300) belong to boot-time processes and are never
//   handed out after a wrap. ScanPos(last, p, n) is PID p's position in that order (position 0
//   is last + 1, or RESERVED when last = n - 1; position n - RESERVED - 1 is last itself); it is
//   ghost, so specs and invariants may use it and code may not. Write AllocPid(used, last): it
//   marks the first free PID in that order as used and returns it, changing nothing else; when
//   every PID in RESERVED, ..., n-1 is taken it returns -1 (Linux returns -EAGAIN) and changes
//   nothing. AllocPid is one atomic step under the kernel lock: nothing else runs meanwhile.
//   The subset is Linux's alloc_pid (idr_alloc_cyclic) in one PID namespace with a fixed
//   pid_max, and the caller stores the result as the next last.
//
// GUIDE
//   Entries R1–R3, W1: one per construct, each an experiment (toggle its step, see the error it
//   fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method below has a SKELETON: the order in which those entries are used.

// BEGIN SPEC
// After a wrap the scan restarts at RESERVED: PIDs below it are never handed out again.
const RESERVED: int := 2

// How many PIDs the scan visits before PID p when it starts after last, in a table of n PIDs:
// last + 1, ..., n - 1 get positions 0, 1, ...; then RESERVED, ..., last (last comes last).
ghost function ScanPos(last: int, p: int, n: int): int
{
  if p > last then p - last - 1 else p - RESERVED + n - last - 1
}
// END SPEC

/* SKELETON · AllocPid
  1. One loop over scan positions, not over PIDs: for k := 0 to n - RESERVED, where
     n = used.Length. There are n - RESERVED PIDs to try.                                      R1
  2. In the body: the PID p at position k, computed from k with a case split: last + 1 + k
     while that is below n, otherwise wrapped back so that it lands on RESERVED (an
     if-then-else expression or an if statement). No step relates p to ScanPos: the verifier
     knows ScanPos(last, p, n) == k by itself.                                                 R3
  3. If p is free: mark it used and return it. The write is followed by return, so it is not
     on the way back to the loop head, and the loop forgets nothing about used: no
     "unchanged" invariant is needed.                                                          R2
  4. After the loop: return -1.                                                                R1
  5. One invariant, the lesson of this problem. In words: every PID in RESERVED, ..., n-1 that
     the scan has already passed is used. State "already passed" through ScanPos, as the
     postconditions do, not as ranges of PIDs. Both postconditions about used PIDs then follow
     with no step: at return p from the invariant at position k, and at return -1 from the
     invariant at k = n - RESERVED.                                                       R1, W1
  Checkpoints. Without the invariant: two errors, "a postcondition could not be proved on this
  return path", at return p (the scan-order postcondition) and at return -1 (every PID in
  RESERVED, ..., n-1 was used). Wrapping to 0 instead of RESERVED: two errors, "this invariant
  could not be proved to be maintained by the loop" on the invariant, and the postcondition RESERVED <= pid < used.Length at return p. Starting at last instead of
  last + 1: two errors, the invariant "not maintained" and the scan-order postcondition at
  return p. Looping k up to n: one error, "index out of range", at used[p]. Choosing p with
  var p :| ... ScanPos(last, p, n) == k; is rejected before verification: "non-ghost variable
  cannot be assigned a value that depends on a ghost".
  Try a checkpoint on a copy: tools/check-file <copy>.
*/

// BEGIN SPEC
method AllocPid(used: array<bool>, last: int) returns (pid: int)
  requires RESERVED <= last < used.Length
  modifies used
  ensures pid == -1 ==> forall q :: RESERVED <= q < used.Length ==> old(used[q])
  ensures pid == -1 ==> used[..] == old(used[..])
  ensures pid != -1 ==> RESERVED <= pid < used.Length && !old(used[pid])
  ensures pid != -1 ==> used[..] == old(used[..])[pid := true]
  ensures pid != -1 ==>
    (forall q :: RESERVED <= q < used.Length && ScanPos(last, q, used.Length) < ScanPos(last, pid, used.Length)
      ==> old(used[q]))
// END SPEC
{
  var n := used.Length;
  for k := 0 to n - RESERVED  // WHY: n - RESERVED PIDs to try; one pass more indexes past the table
    invariant forall q :: RESERVED <= q < n && ScanPos(last, q, n) < k ==> used[q]
  {
    var p := if last + 1 + k < n then last + 1 + k else last + 1 + k - n + RESERVED;  // WHY: the wrap lands on RESERVED, not 0
    if !used[p] {
      used[p] := true;  // WHY: followed by return, so the loop head never sees this write: no "unchanged" invariant
      return p;
    }
  }
  return -1;
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Walk the scan order one position k at a time (R1): compute the PID at position k (R3), take
    it if it is free and return at once (R2), and return -1 after the loop (R1). W1 walks a round
    table the same way, but carries its answer to the end instead of returning early.
H2. The loop needs exactly one invariant: every PID in RESERVED, ..., n-1 at a scan position
    below k is used, written with ScanPos exactly as the last ensures is (R1). Compute p with the
    same case split as ScanPos: last + 1 + k while that is still a PID, and once it reaches n the
    scan has used up last + 1, ..., n-1 and continues at RESERVED (R3). Test only compiled values
    in the body, and put the write right before the return, so no frame invariant is needed (R2).
H3. invariant forall q :: RESERVED <= q < n && ScanPos(last, q, n) < k ==> used[q]
*/
