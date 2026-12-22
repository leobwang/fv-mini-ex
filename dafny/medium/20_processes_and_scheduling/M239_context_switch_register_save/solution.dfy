// M239 | Context switch saves and restores registers | 10-15 min | array2, modifies of two arrays, loop modifies clause, frame invariant, method call contracts, bodyless method, processes, context switch
// GOAL
//   A CPU's NREGS = 8 registers are regs: array<int>. While thread t is not running, the kernel
//   keeps its registers in row t of saved: array2<int> (a 2-D array; row t is saved[t, 0..7]).
//   old(e) is e when the method started. Write Switch(regs, saved, from, to), the context switch
//   from thread `from` to thread `to`: save regs into row `from`, then load the old row `to` into
//   regs; no other row changes. Switch is one atomic step under the kernel lock: nothing else runs
//   meanwhile. Write it with loops: the BANNED line forbids `|` and `<-` outside the spec, which
//   rules out the aggregate `forall k | ... { ... }` statement (and `||`, not needed here).
//   Then write RoundTrip(regs, saved, a, b) as three calls: switch a -> b, RunThread(regs), switch
//   b -> a. RunThread is frozen (in a spec region: given, not to be changed); it has no body, so
//   it may leave any values in regs and writes nothing else. The verifier checks only RoundTrip's
//   net effect, so a loop that saves row a directly passes too: the exercise is the three calls.
//   Subset: x86-64's callee-saved rbx, rbp, r12-r15 plus rsp and rip, saved to a per-thread area
//   as in xv6's swtch; no FPU/SSE state, flags, segment registers, CR3 or kernel stacks.
// BANNED: |, <-
//
// GUIDE
//   Entries R1–R4, W1: one per construct, each an experiment (toggle its step, see the error it
//   fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each method below has a SKELETON: the order in which those entries are used.

// BEGIN SPEC
// The number of registers: rbx, rbp, r12, r13, r14, r15, rsp, rip are indices 0..7.
const NREGS: int := 8

// Another thread runs: it may leave any values in regs, and it writes nothing else.
method RunThread(regs: array<int>)
  modifies regs
// END SPEC

/* SKELETON · Switch
  1. Save first: a loop k := 0 to NREGS that copies regs[k] into saved[from, k].           R1, R2
  2. Its invariants (R2): the part of row `from` already written holds the old registers
     (the first ensures with k for NREGS), and every other row is untouched (the third
     ensures as it stands).
  3. The method may write both arrays, so a loop that writes one of them forgets the cells of
     BOTH at its head. Give each loop one line saying which array it writes.                R3
  4. Then load: a second loop k := 0 to NREGS that copies saved[to, k] into regs[k], with
     one invariant: the part of regs already loaded is the old row `to` (the second ensures
     with k for NREGS). Row `to` reaches this loop intact: step 1 left every row but `from`
     alone, and to != from.                                                                 R2
  5. Nothing after the loops: the ensures are the invariants at k = NREGS (no step).
  Checkpoints. Without the save loop's line from step 3: one error, "this invariant could not
  be proved to be maintained by the loop", on the row-`from` invariant. Without the load
  loop's line from step 3: three errors, "a postcondition could not be proved on this return
  path" at the first and the third ensures, and "this invariant could not be proved to be
  maintained by the loop" on the load invariant. Without the "other rows" invariant: two
  errors, the third ensures and "maintained" on the load invariant. The load loop before the
  save loop: one error, "maintained", on the row-`from` invariant (the save then copies the
  NEW registers).
  Try a checkpoint on a copy: tools/check-file <copy>.
*/

// BEGIN SPEC
method Switch(regs: array<int>, saved: array2<int>, from: int, to: int)
  requires regs.Length == NREGS && saved.Length1 == NREGS
  requires 0 <= from < saved.Length0 && 0 <= to < saved.Length0 && from != to
  modifies regs, saved
  ensures forall k :: 0 <= k < NREGS ==> saved[from, k] == old(regs[k])
  ensures forall k :: 0 <= k < NREGS ==> regs[k] == old(saved[to, k])
  ensures forall t, k :: 0 <= t < saved.Length0 && t != from && 0 <= k < NREGS ==>
    saved[t, k] == old(saved[t, k])
// END SPEC
{
  for k := 0 to NREGS
    invariant forall j :: 0 <= j < k ==> saved[from, j] == old(regs[j])
    invariant forall t, j :: 0 <= t < saved.Length0 && t != from && 0 <= j < NREGS ==>
      saved[t, j] == old(saved[t, j])
    modifies saved  // WHY: the method may write regs too; without this the loop forgets regs, and copies unknown values
  {
    saved[from, k] := regs[k];
  }
  for k := 0 to NREGS  // WHY: load AFTER saving; loading first overwrites the registers before they are saved
    invariant forall j :: 0 <= j < k ==> regs[j] == old(saved[to, j])
    modifies regs  // WHY: keeps all of saved, so row from (just saved) and row to (being read) survive the loop
  {
    regs[k] := saved[to, k];
  }
}

/* SKELETON · RoundTrip
  1. Switch(regs, saved, a, b): a's registers go to row a, b's come in.                      R4
  2. RunThread(regs): b runs. Afterwards regs is unknown, but saved is a different object
     outside RunThread's modifies, so every row is exactly as step 1 left it.                R4
  3. Switch(regs, saved, b, a): b's registers go to row b, row a comes back into regs.       R4
  No step beyond the three calls: Switch's ensures (each `old` meaning the state just before
  that call) and RunThread's frame give all three ensures. The verifier checks only that net
  effect, not which calls you make: a save loop on row a passes too, and so does the body
  without step 2, since no ensures can tell whether b ran.
  Checkpoints. The empty body: one error, "a postcondition could not be proved on this return
  path", at the ensures about saved[a, k]. Without step 1: one error, the same message at
  regs[..] == old(regs[..]). Without step 2: it still verifies.
  Try a checkpoint on a copy: tools/check-file <copy>.
*/

// BEGIN SPEC
method RoundTrip(regs: array<int>, saved: array2<int>, a: int, b: int)
  requires regs.Length == NREGS && saved.Length1 == NREGS
  requires 0 <= a < saved.Length0 && 0 <= b < saved.Length0 && a != b
  modifies regs, saved
  ensures regs[..] == old(regs[..])
  ensures forall k :: 0 <= k < NREGS ==> saved[a, k] == old(regs[k])
  ensures forall t, k :: 0 <= t < saved.Length0 && t != a && t != b && 0 <= k < NREGS ==>
    saved[t, k] == old(saved[t, k])
// END SPEC
{
  Switch(regs, saved, a, b);
  RunThread(regs);  // WHY: modifies only regs, so every row of saved (row a included) is kept across it
  Switch(regs, saved, b, a);
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Switch is two loops over the 8 registers, save then load (R1, R2), and each loop must say
    which array it writes (R3). RoundTrip is three calls (R4). W1 is a save loop that can stop
    early, on a mixing desk.
H2. Save loop: two invariants, row `from` right up to k and every other row untouched (R2),
    plus a `modifies saved` line, so regs is kept (R3). Load loop: one invariant, regs right up
    to k, plus a `modifies regs` line, so saved is kept (R3). Bodies: saved[from, k] := regs[k];
    and regs[k] := saved[to, k];
H3. Save loop:
      invariant forall j :: 0 <= j < k ==> saved[from, j] == old(regs[j])
      invariant forall t, j :: 0 <= t < saved.Length0 && t != from && 0 <= j < NREGS ==>
        saved[t, j] == old(saved[t, j])
      modifies saved
    Load loop:
      invariant forall j :: 0 <= j < k ==> regs[j] == old(saved[to, j])
      modifies regs
    RoundTrip: Switch(regs, saved, a, b); RunThread(regs); Switch(regs, saved, b, a);
*/
