// E135 | Process state transitions | 2-3 min | transition table, set of tuples, match on a pair, wildcard case, legal-or-ignored ensures, state machine, process lifecycle
// GOAL
//   The textbook five-state life of ONE process. PState: New (created, not yet admitted to the
//   scheduler), Ready (runnable, waiting for a CPU), Running (on a CPU), Blocked (waiting for an
//   event such as I/O), Zombie (exited; its exit status is not yet collected, which is a later
//   problem). Event: Admit (the scheduler takes the new process), Dispatch (it gets the CPU),
//   Preempt (a timer interrupt takes the CPU back), Block (it waits for I/O), Wake (the I/O is
//   done), Exit (it calls exit). Table is the transition table: a triple (s, e, t) in Table says
//   "in state s, event e moves the process to state t". Each event is one atomic step (one big
//   kernel lock). Write Step(s, e), the state after event e: the move's target when (s, e) has a
//   row in Table, and s itself when it has none (the event is ignored). The ensures says exactly
//   that.
//
// GUIDE
//   Entries R1–R3: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The function below has a SKELETON: the order in which those entries are used.

/* SKELETON · Step
  1. Read Table row by row: each row (s, e, t) is one legal move. There are six, and no two
     rows share the same (s, e), so every pair has at most one target.                        R1
  2. The body is one match on the pair, `match (s, e)`, with one case per row: the row
     (s, e, t) becomes the case (s, e) => t.                                                  R2
  3. Last, one wildcard case for every pair with no row: the event is ignored, so the answer
     is s. It must come after the six rows (the first case that fits wins).                   R2
  4. Nothing else to write: the ensures is checked case by case, the six rows on its left
     side and the wildcard on its right side, whose "no row for (s, e)" the verifier reads off
     Table by itself.                                                                         R3
  Checkpoints. The stub s: one error, "a postcondition could not be proved on this return
  path", at the s, with the ensures as related location. A row left out: the same error, at
  the s of the wildcard case. A wrong target (Wake to Running): the same error, at that case's
  Running. The wildcard first: "Warning: this branch is redundant" on four of the six rows
  below it, plus the same error at the wildcard's s. No wildcard: five errors "missing case in
  match expression: _#Make2(New, Exit)" and the like, before verification.
*/

// BEGIN SPEC
datatype PState = New | Ready | Running | Blocked | Zombie
datatype Event = Admit | Dispatch | Preempt | Block | Wake | Exit

const Table: set<(PState, Event, PState)> := {
  (New, Admit, Ready),
  (Ready, Dispatch, Running),
  (Running, Preempt, Ready),
  (Running, Block, Blocked),
  (Blocked, Wake, Ready),
  (Running, Exit, Zombie)
}

function Step(s: PState, e: Event): PState
  ensures (s, e, Step(s, e)) in Table || (Step(s, e) == s && forall t :: (s, e, t) !in Table)
// END SPEC
{
  match (s, e)
  case (New, Admit) => Ready
  case (Ready, Dispatch) => Running
  case (Running, Preempt) => Ready
  case (Running, Block) => Blocked
  case (Blocked, Wake) => Ready
  case (Running, Exit) => Zombie
  case _ => s   // WHY: last; the first case that fits wins, so a wildcard first hides every row
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Table is the whole specification: copy its six rows into a match on the pair (R1, R2),
    as W1 does for the door.
H2. match (s, e), one case (s, e) => t per row, then `case _ => s` LAST (R2). The ensures needs
    no help (R3).
H3. match (s, e)
    case (New, Admit) => Ready
    case (Ready, Dispatch) => Running
    …   (the four other rows the same way)
    case _ => s
*/
