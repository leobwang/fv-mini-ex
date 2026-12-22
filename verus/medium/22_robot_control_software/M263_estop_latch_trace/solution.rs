// M263 | Emergency-stop latch over an input trace | 15-20 min | latch state vs exists/forall trace spec, run-length counter, triggers on a named spec fn, iff invariants
// GOAL
//   The emergency-stop latch between the operator's panel and the motor of a robot base. Subset
//   modeled from ISO 13850: a stop stays latched until someone resets it, and the reset itself must
//   not start the motor. A real "category 0" stop removes the motor's power at once; here that is
//   modeled as sending speed 0. Added here: the reset button has to be held for `hold` steps in a
//   row (hold >= 1), so that a bump does not count. Left out: relays, redundant channels, real time.
//   Time is discrete: j counts control steps. ins[j] is what the latch reads at step j:
//     pressed   the emergency-stop button is down
//     reset     the reset button is down
//     cmd       the commanded motor speed, in mm per step (negative = backwards)
//   Step k completes a valid reset if at each of the last `hold` steps, k included, the reset button
//   is down, the stop button is up and cmd is 0. The trace must be long enough: no step before step
//   hold - 1 can complete one. The motor is stopped at step j if the stop button was pressed at some
//   step i <= j and no step after i, up to j, completed a valid reset.
//   Return the speeds sent to the motor: out[j] is 0 while stopped, and ins[j].cmd otherwise.
//   Example, hold = 2 (P = stop pressed, R = reset down, the number is cmd):
//     step j     0     1     2     3     4     5     6     7
//     ins[j]     5    P 5    5    R 0    5    R 0   R 0    5
//     out[j]     5     0     0     0     0     0     0     5
//   The reset at step 3 is too short. Step 6 completes a valid reset, and step 7 may move again.
//
// GUIDE
//   Entries R1–R5: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · run
  1. Three variables: the output (a new Vec); latched: bool, start false; and held: usize, start 0:
     how many steps in a row, ending at the last step seen, asked for a reset.          R3, R4, R5
  2. One loop: for j in 0..ins.len(). At the top of a pass the last step seen is j - 1.         R3
  3. Invariants:
       out.len() == j            where the next push lands                                      R5
       forall|k: int| … ==> …    every entry pushed so far is right                             R5
       latched <==> …            the spec's "stopped", at the last step seen                    R3
       held <= …                 so that held's next `+ 1` cannot overflow                      R4
       forall|m: int| … ==> …    each of the last held steps asks for a reset                   R4
       one more fact about held  the row really starts there, so held is not too small. No entry
                                 gives it: R4's last probe shows what is missing without it.
     `1 <= hold` need not be restated if the body tests `pressed` first (step 4).
  4. In the body, in this order: read ins[j]; update held; write one assert that names the spec's
     valid_reset at step j and says, with `<==>`, which test on held it is (R2); update latched, a
     press first and a completed reset second (W1); push the speed. A press at step j is its own
     witness for the spec's `exists` (R1): the code tests its `pressed`, so nothing to write.
  5. After the loop, return the Vec. Nothing more to add: the invariants at j = ins.len() are the
     postconditions.
  Checkpoints.
  - Without the step-4 assert: "invariant not satisfied at end of loop body" twice, on the entries
    invariant and on the latched invariant.
  - Without the "last held steps" invariant, or without the "one more fact": "assertion failed" on
    the step-4 assert. Both give the same tree. To see which half is missing, split the assert into
    two, one with `==>` for each direction. "held is large enough ==> valid_reset" fails without the
    "last held steps" invariant, and "valid_reset ==> held is large enough" fails without the other.
  - Without held <= …: "possible arithmetic underflow/overflow" on held + 1, and "assertion failed" on
    the step-4 assert.
  - Without the latched invariant, or with the push before latched is updated: "invariant not
    satisfied at end of loop body" on the entries invariant only.
  - Clearing latched after a single step that asks for a reset, whatever held is: "invariant not
    satisfied at end of loop body" on the entries and latched invariants. Testing held before pressed
    gives the same two errors until `1 <= hold` is restated in the invariant.
  - The loop with no invariants and no step-4 assert: "postcondition not satisfied" on both clauses,
    and "possible arithmetic underflow/overflow" on held + 1. With the assert kept: also "assertion
    failed" on it.
  (Try a checkpoint on a copy of this file: tools/check-file <copy>.)
*/
// BEGIN SPEC
#[derive(Clone, Copy)]
struct In { pressed: bool, reset: bool, cmd: i32 }

// At this step the operator asks for a reset, and the motor is not commanded to move.
spec fn asks_reset(i: In) -> bool {
    i.reset && !i.pressed && i.cmd == 0
}

// Step k completes a valid reset: the last `hold` steps, k included, all ask for it.
spec fn valid_reset(s: Seq<In>, hold: int, k: int) -> bool {
    &&& hold <= k + 1
    &&& forall|m: int| k - hold < m <= k ==> asks_reset(#[trigger] s[m])
}

// Stopped at step j: a press at some step i <= j, and no valid reset after it, up to j.
spec fn tripped_since_reset(s: Seq<In>, hold: int, j: int) -> bool {
    exists|i: int| 0 <= i <= j && #[trigger] s[i].pressed
        && forall|k: int| i < k <= j ==> !#[trigger] valid_reset(s, hold, k)
}

fn run(ins: &Vec<In>, hold: usize) -> (out: Vec<i32>)
    requires
        1 <= hold,
    ensures
        out.len() == ins.len(),
        forall|j: int| 0 <= j < ins.len() ==>
            #[trigger] out[j] == if tripped_since_reset(ins@, hold as int, j) { 0 } else { ins[j].cmd },
// END SPEC
{
    let mut out: Vec<i32> = Vec::new();
    let mut latched = false;
    let mut held: usize = 0;
    for j in 0..ins.len()
        invariant
            out.len() == j,
            forall|k: int| 0 <= k < j ==>
                #[trigger] out[k] == if tripped_since_reset(ins@, hold as int, k) { 0 } else { ins[k].cmd },
            latched <==> tripped_since_reset(ins@, hold as int, j - 1),
            held <= j,
            forall|m: int| j - held <= m < j ==> asks_reset(#[trigger] ins[m]),
            held < j ==> !asks_reset(ins[j - held - 1]),
    {
        let x = ins[j];
        if x.reset && !x.pressed && x.cmd == 0 {
            held = held + 1;
        } else {
            held = 0;
        }
        // WHY: names valid_reset at step j, the only new step the spec's "no valid reset" ranges over.
        assert(held >= hold <==> valid_reset(ins@, hold as int, j as int));
        if x.pressed {
            latched = true;
        } else if held >= hold {
            latched = false;
        }
        out.push(if latched { 0 } else { x.cmd });
    }
    out
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The spec looks back over the whole trace, but the code needs only two values from the past: is
    the stop latched, and for how many steps in a row has a reset been asked for (W1's loop, with
    R4's counter next to its flag).
H2. The latched invariant is the spec's own predicate at step j - 1 (R3). The step that clears it is
    a valid reset, a condition over several steps, so name it at step j and tie it to the counter
    (R2). For the direction "valid reset ==> held >= hold", the verifier needs one step inside the
    last `hold` steps that did not ask: the one just before the row that held counts.
H3. invariant latched <==> tripped_since_reset(ins@, hold as int, j - 1), held <= j,
        forall|m: int| j - held <= m < j ==> asks_reset(#[trigger] ins[m]),
        held < j ==> !asks_reset(ins[j - held - 1]),
    body, after updating held: assert(held >= hold <==> valid_reset(ins@, hold as int, j as int));
*/
