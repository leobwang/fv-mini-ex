// H159 | Rollback netcode: a late input gives the state as if it had been known | 45-90 min | window invariant over two rings (snapshots, inputs), ghost input history, fold over a Seq prefix, take/update/push, trigger choice and matching loops, resimulation loop, arrays [T; N] in a &mut struct [R67]
// GOAL
//   Online games hide network delay with rollback. Your machine simulates frame k now, with a guess
//   (a prediction) of the remote player's input. When the true input for an earlier frame f arrives
//   late, the game goes back to its saved state of frame f, puts the true input in, and simulates
//   the frames f, f + 1, ... again. You prove that this gives exactly the state of a game that knew
//   the true input from the start.
//   The game is one-dimensional. A World has a position x and a velocity v (metres, and metres per
//   frame), both Q16.16 fixed point in an i32: the integer n stands for n / 0x1_0000. The input of a
//   frame is one byte: 1 thrusts left, 2 thrusts right, anything else does nothing. step(w, inp) is
//   the world one frame later: the velocity changes by THRUST and is cut to -V_MAX ..= V_MAX, then
//   the position moves by the new velocity and is cut to -ARENA ..= ARENA. run(w0, ins) is the
//   world after the inputs ins[0], ins[1], ..., in that order, starting from w0. Both are given, and
//   so is step_exec, which computes step. No proof here needs to look inside step.
//   A Session is a running game. Compiled code has only:
//     frame       how many frames were simulated: the inputs so far are those of 0 .. frame - 1
//     cur         the world after them
//     snaps, ins  two arrays of C = 8 slots, for saved worlds (snapshots) and for inputs
//   So a frame older than the last C cannot be kept, and simulating again from the start is
//   impossible. The full story is ghost state, which only the verifier sees: the starting world w0,
//   and hist, the input used for each frame.
//   Write wf ("well formed"), the invariant that says what the two arrays hold. Then implement:
//     new(w0)          a session at frame 0;
//     advance(inp)     simulate one frame with the input inp (true or predicted);
//     correct(f, inp)  the input of frame f was really inp. Frame f is one of the last C frames:
//                      f < frame and frame - f <= C. Afterwards cur is the run over the corrected
//                      history, frame is unchanged, and wf holds, so more corrections can follow.
//   Example, from x = 0, v = 0: three frames with the predicted input 0 leave x = 0. Then correct(0, 2):
//   the thrust in frame 0 gives v = 0x400 (1/64 m per frame) in all three frames, so x = 0xC00.
//   The last function, late_or_known, is given: it uses your contracts to show that a game with a
//   corrected input and a game that always knew it end in the same world.
//
// GUIDE
//   Entries R1–R8 and worked combinations W1–W2, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   wf and each function below have a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · wf
  Start here: while wf is false, no session exists, so advance and correct pass without doing anything.
  One conjunct (`&&&`) per role:
    the ghost history has one input per frame so far                                           R2
    cur is the run over the whole history
    the window: a forall over frame numbers g, not over slots, for the last C frames only
    (fewer when fewer frames exist). It says what slot g % C of each array holds:              R3
      snaps   a world. Decide which one: the world before frame g, or the one after it.
              correct must be able to start again at the oldest frame of the window.       R1, R6
      ins     an input. The simulation after a correction reads the later ones again.
  Mark the slot number as the trigger, with parentheses: #[trigger] (g % (C as int)).          R4
  Checkpoints, with the solution's functions.
  - Without #[trigger]: "Resource limit (rlimit) exceeded" in restore, advance and correct.
  - Without the length of the history: "postcondition not satisfied" on final(self).wf() in
    advance, and in correct "precondition not satisfied" at the call of lemma_prefix_unchanged and
    "invariant not satisfied before loop" on the length of the corrected history.
  - Without the ins part: "invariant not satisfied before loop" on correct's invariant about ins.
  - Without the snaps part: "postcondition not satisfied" in restore, and "invariant not satisfied
    before loop" on correct's invariant about snaps.
  - A window of C - 1 frames: the same two errors, and "invariant not satisfied before loop" on
    the invariant about ins as well.
  - A window with no lower end (all frames): "postcondition not satisfied" on final(self).wf() in
    advance and in correct: new inputs overwrite the slots of the old ones.
  - No 0 <= g: "postcondition not satisfied" on s.wf() in new, and on final(self).wf() in advance
    and correct.
  (Try a checkpoint on a copy of this file: tools/check-file <copy>.)
*/
// BEGIN SPEC
const C: usize = 8;             // slots per array: how many frames back a correction may reach

// Limits, in Q16.16: one unit is 1/0x1_0000.
const ARENA: i32 = 0x64_0000;   // largest |x|: 100 m
const V_MAX: i32 = 0x4000;      // largest |v|: 1/4 m per frame
const THRUST: i32 = 0x400;      // 1/64 m per frame, per frame

#[derive(Clone, Copy)]
struct World {
    x: i32,
    v: i32,
}

// x, or the nearer end of lo ..= hi when x lies outside it.
spec fn clamp(x: int, lo: int, hi: int) -> int {
    if x < lo { lo } else if x > hi { hi } else { x }
}

// The world one frame later. Input 1 thrusts left, 2 right, any other byte does nothing.
spec fn step(w: World, inp: u8) -> World {
    let dv = if inp == 1 { -THRUST } else if inp == 2 { THRUST as int } else { 0 };
    let v1 = clamp(w.v + dv, -V_MAX, V_MAX as int);
    World { x: clamp(w.x + v1, -ARENA, ARENA as int) as i32, v: v1 as i32 }
}

fn clamp_exec(x: i64, lim: i32) -> (r: i32)
    requires
        0 <= lim,
    ensures
        r == clamp(x as int, -lim, lim as int),
{
    if x < -(lim as i64) { -lim } else if x > lim as i64 { lim } else { x as i32 }
}

fn step_exec(w: World, inp: u8) -> (r: World)
    ensures
        r == step(w, inp),
{
    let dv: i64 = if inp == 1 { -(THRUST as i64) } else if inp == 2 { THRUST as i64 } else { 0 };
    let v1 = clamp_exec(w.v as i64 + dv, V_MAX);
    World { x: clamp_exec(w.x as i64 + v1 as i64, ARENA), v: v1 }
}

// The world after the inputs ins[0], ins[1], ..., starting from w0.
spec fn run(w0: World, ins: Seq<u8>) -> World
    decreases ins.len(),
{
    if ins.len() == 0 { w0 } else { step(run(w0, ins.drop_last()), ins.last()) }
}

// Given: two different frames that are less than C apart have different slots.
proof fn lemma_slots_differ(k: int)
    ensures
        forall|g: int| k - C < g < k ==> #[trigger] (g % (C as int)) != k % (C as int),
{
}

struct Session {
    snaps: [World; C],
    ins: [u8; C],
    frame: u64,
    cur: World,
    w0: Ghost<World>,
    hist: Ghost<Seq<u8>>,
}

impl Session {
    /// The invariant: you choose the body.
    spec fn wf(&self) -> bool
// END SPEC
    {
        &&& self.hist@.len() == self.frame
        &&& self.cur == run(self.w0@, self.hist@)
        &&& forall|g: int|
            0 <= g < self.frame && self.frame - C <= g ==> {
                &&& self.snaps[#[trigger] (g % (C as int))] == run(self.w0@, self.hist@.take(g))
                &&& self.ins[g % (C as int)] == self.hist@[g]
            }
    }
}

// MILESTONE (optional: change or delete)
// One more input is one more step.
proof fn lemma_run_snoc(w0: World, s: Seq<u8>, a: u8)
    ensures
        run(w0, s.push(a)) == step(run(w0, s), a),
{
    assert(s.push(a).drop_last() =~= s);
}

// MILESTONE (optional: change or delete)
// Changing the input of frame f does not change the world before frame g, for g <= f.
proof fn lemma_prefix_unchanged(w0: World, s: Seq<u8>, f: int, a: u8, g: int)
    requires
        0 <= g <= f < s.len(),
    ensures
        run(w0, s.update(f, a).take(g)) == run(w0, s.take(g)),
{
    assert(s.update(f, a).take(g) =~= s.take(g));
}

/* SKELETON · new
  1. A struct literal. No frame exists yet, so the window is empty and the arrays may hold anything
     of the right type: [x; C] is C copies of x.                                              R1, R3
  2. cur and the ghost start are both w0, and the history is empty.                             R2
  Checkpoint. With cur a world of zeros: "postcondition not satisfied" on s.cur == w0 and on
  s.wf().
*/
// BEGIN SPEC
impl Session {
    fn new(w0: World) -> (s: Session)
        ensures
            s.w0@ == w0,
            s.hist@ == Seq::<u8>::empty(),
            s.frame == 0,
            s.cur == w0,
            s.wf(),
// END SPEC
    {
        Session { snaps: [w0; C], ins: [0u8; C], frame: 0, cur: w0, w0: Ghost(w0), hist: Ghost(Seq::empty()) }
    }

    /* SKELETON · advance
      1. Frame number frame goes to slot frame % C. Save there what wf says the slot must hold: a
         world and an input. The order of this and of the simulation step matters.              R1, W1
      2. Simulate the frame with step_exec, and count it.
      3. The ghost history gets one input longer.                                              R2, W1
      4. The old snapshots are runs over prefixes of the OLD history. Show that the prefixes of the
         new history are the same, for every old g and for the whole old history.               R6, R7
      5. Nothing is left in the slot just written that the window still needs: the given
         lemma_slots_differ at the old frame number. With the rest of the file solved, the verifier
         finds this by itself. While a milestone or new still fails, it may not: keep the call.
      Checkpoints.
      - The snapshot taken after the simulation step, or no snapshot, or the input not stored:
        "postcondition not satisfied" on final(self).wf().
      - Without step 3: "postcondition not satisfied" on the final(self).hist@ clause and on the
        final(self).cur clause.
      - Without step 4: "postcondition not satisfied" on the final(self).cur clause and on
        final(self).wf().
      (Try a checkpoint on a copy of this file: tools/check-file <copy>.)
    */
// BEGIN SPEC
    fn advance(&mut self, inp: u8)
        requires
            old(self).wf(),
            old(self).frame < u64::MAX,
        ensures
            final(self).w0@ == old(self).w0@,
            final(self).hist@ == old(self).hist@.push(inp),
            final(self).frame == old(self).frame + 1,
            final(self).cur == run(old(self).w0@, final(self).hist@),
            final(self).wf(),
// END SPEC
    {
        let i = (self.frame % C as u64) as usize;
        self.snaps[i] = self.cur;  // WHY: the world BEFORE the frame; correct starts from it
        self.ins[i] = inp;
        self.cur = step_exec(self.cur, inp);
        self.frame = self.frame + 1;
        proof {
            let h = self.hist@;
            self.hist@ = h.push(inp);
            assert forall|g: int| 0 <= g <= h.len() implies self.hist@.take(g) == #[trigger] h.take(g) by {
                assert(self.hist@.take(g) =~= h.take(g));
            }
            assert(h.take(h.len() as int) =~= h);
            lemma_slots_differ(h.len() as int);
        }
    }

    // MILESTONE (optional: change or delete)
    // The world before frame f, for one of the last C frames.
    fn restore(&self, f: u64) -> (w: World)
        requires
            self.wf(),
            f < self.frame,
            self.frame - f <= C,
        ensures
            w == run(self.w0@, self.hist@.take(f as int)),
    {
        self.snaps[(f % C as u64) as usize]
    }

    /* SKELETON · correct
      1. Go back: the world before frame f is saved in this session (milestone restore).         R3, R4
      2. Put the true input into ins, and into the ghost history. Name the corrected history
         (`let ghost`), because the loop talks about it.                                         R2
      3. The snapshots of the frames up to f are still right: lemma_prefix_unchanged, for every
         g <= f.                                                                              R6, R7
      4. Simulate the frames f .. frame - 1 again: for k in f..self.frame. Before frame k is
         simulated, its snapshot has to be replaced.                                          R8, W2
         Invariants:
           the corrected history has one input per frame, and frame - f <= C: facts from before
             the loop that the body needs                                                       R8
           the running world: which run is it, before frame k?                                  W2
           the snapshots: which frames of the window have the right one in their slot before
             frame k is simulated? wf needs the whole window when the loop ends                 R4
           the inputs: the same question. The body reads them from ins                          R4
      5. In the body: the first k + 1 inputs are the first k and one more, so the run is one step
         longer (lemma_run_snoc).                                                            R5, W2
         That the new snapshot leaves the slots of the frames before k alone is again
         lemma_slots_differ, at k. The call is optional here: the solution verifies without it.
      6. After the loop: store the world in cur. The loop ends with the run over the first `frame`
         inputs of the corrected history. That prefix is the whole corrected history: say so.    W2
      Checkpoints.
      - The simulation started from cur instead of step 1: "invariant not satisfied before loop" on
        the running world.
      - The true input not put into ins: "invariant not satisfied before loop" on the inputs.
      - Without step 3: "invariant not satisfied before loop" on the running world and on the
        snapshots.
      - The snapshots not replaced, or the world AFTER frame k stored in slot (k + 1) % C: "invariant
        not satisfied at end of loop body" on the snapshots. At k = frame - 1 that slot belongs to
        frame - C, the oldest one, which is still needed.
      - The snapshot invariant only from f on, or missing: "postcondition not satisfied" on
        final(self).wf().
      - Without the length of the corrected history: "assertion failed" on the fact of step 5 about
        the first k + 1 inputs.
      - Without frame - f <= C, or without the invariant on the inputs, or without step 5: "invariant
        not satisfied at end of loop body" on the running world.
      - Without step 6's last fact, or without storing cur: "postcondition not satisfied" on the
        final(self).cur clause and on final(self).wf().
      (Try a checkpoint on a copy of this file: tools/check-file <copy>.)
    */
// BEGIN SPEC
    fn correct(&mut self, f: u64, inp: u8)
        requires
            old(self).wf(),
            f < old(self).frame,
            old(self).frame - f <= C,
        ensures
            final(self).w0@ == old(self).w0@,
            final(self).hist@ == old(self).hist@.update(f as int, inp),
            final(self).frame == old(self).frame,
            final(self).cur == run(old(self).w0@, final(self).hist@),
            final(self).wf(),
// END SPEC
    {
        let mut w = self.restore(f);
        self.ins[(f % C as u64) as usize] = inp;
        let ghost h = self.hist@;
        let ghost h1 = h.update(f as int, inp);
        proof {
            self.hist@ = h1;
            assert forall|g: int| 0 <= g <= f implies run(self.w0@, h1.take(g)) == run(self.w0@, #[trigger] h.take(g)) by {
                lemma_prefix_unchanged(self.w0@, h, f as int, inp, g);
            }
        }
        for k in f..self.frame
            invariant
                h1.len() == self.frame,
                self.frame - f <= C,
                w == run(self.w0@, h1.take(k as int)),
                forall|g: int|
                    0 <= g < k && self.frame - C <= g
                        ==> self.snaps[#[trigger] (g % (C as int))] == run(self.w0@, h1.take(g)),
                forall|g: int|
                    0 <= g < self.frame && self.frame - C <= g
                        ==> self.ins[#[trigger] (g % (C as int))] == h1[g],
        {
            let i = (k % C as u64) as usize;
            self.snaps[i] = w;
            w = step_exec(w, self.ins[i]);
            proof {
                assert(h1.take(k + 1) =~= h1.take(k as int).push(h1[k as int]));
                lemma_run_snoc(self.w0@, h1.take(k as int), h1[k as int]);
                lemma_slots_differ(k as int);
            }
        }
        self.cur = w;
        assert(h1.take(h1.len() as int) =~= h1);
    }
}

// BEGIN SPEC
// Given: frame 1 runs with the predicted input p, and its true input b arrives after frame 2. The
// result is the same as for a game that had b in time.
fn late_or_known(w0: World, a: u8, p: u8, b: u8, c: u8) -> (r: (World, World))
    ensures
        r.0 == r.1,
        r.0 == run(w0, seq![a, b, c]),
{
    let mut late = Session::new(w0);
    late.advance(a);
    late.advance(p);
    late.advance(c);
    late.correct(1, b);
    let mut known = Session::new(w0);
    known.advance(a);
    known.advance(b);
    known.advance(c);
    assert(late.hist@ =~= seq![a, b, c]);
    assert(known.hist@ =~= seq![a, b, c]);
    (late.cur, known.cur)
}
// END SPEC

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Everything follows from wf. Ask what correct needs to find in the arrays: a world to start from,
    and the inputs of the frames it simulates again. advance is W1 with two arrays. correct is W2,
    but it also leaves every array slot right for the next correction.
H2. wf: hist has length frame, cur is run(w0, hist), and for 0 <= g < frame with frame - C <= g, slot
    g % C holds the world BEFORE frame g, which is the run over the first g inputs (R6), and input g
    (R3, trigger: R4). advance: save cur and inp, then step. hist.push(inp).take(g) =~= hist.take(g)
    for every old g (R7). correct: load the snapshot of f, change ins, then for each k from f: save
    the running world w, then step it with the stored input. Invariants: w is the run over the
    first k corrected inputs, the snapshots g < k of the window are right, all inputs are right.
H3. wf: forall|g: int| 0 <= g < self.frame && self.frame - C <= g ==> {
            &&& self.snaps[#[trigger] (g % (C as int))] == run(self.w0@, self.hist@.take(g))
            &&& self.ins[g % (C as int)] == self.hist@[g]
        }
    correct, with `let ghost h1 = self.hist@.update(f as int, inp);`, invariant
            h1.len() == self.frame,
            self.frame - f <= C,
            w == run(self.w0@, h1.take(k as int)),
            forall|g: int| 0 <= g < k && self.frame - C <= g
                ==> self.snaps[#[trigger] (g % (C as int))] == run(self.w0@, h1.take(g)),
            forall|g: int| 0 <= g < self.frame && self.frame - C <= g
                ==> self.ins[#[trigger] (g % (C as int))] == h1[g],
        body: self.snaps[i] = w; w = step_exec(w, self.ins[i]); then
            assert(h1.take(k + 1) =~= h1.take(k as int).push(h1[k as int]));
            lemma_run_snoc(self.w0@, h1.take(k as int), h1[k as int]);
        after the loop: assert(h1.take(h1.len() as int) =~= h1);
    The two lemmas: assert(s.push(a).drop_last() =~= s); assert(s.update(f, a).take(g) =~= s.take(g));
*/
