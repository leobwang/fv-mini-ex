// H133 | Three-stage cp.async pipeline is safe | 1-2 h | spec-level state machine (enum + struct, struct update syntax), program counter decoded by / and % by a literal, phase-dependent invariant conjuncts, ring-window forall with a % trigger, learner-found inductive invariant, Step enum of labels, induction over the positions of a run, assert forall, concrete counterexample trace, milestones
// GOAL
//   Model: the PTX ISA async copy, only cp.async (one group per tile), cp.async.commit_group
//   and cp.async.wait_group N, as the CUTLASS MmaMultistage (sm80) mainloop and Triton's
//   num_stages=3 use them. One thread block, spec level, STAGES = stages() = 3. A GEMM's
//   K-loop (the loop over tiles of the reduction dimension K) streams tiles 0 .. tiles - 1
//   through 3 shared-memory slots, tile t in slot t % 3. A Slot is Empty, InFlight(t) (tile
//   t's copy is issued and has not landed) or Ready(t).
//   A state St has pc (the program counter: instructions run so far), committed and completed
//   (the groups committed and completed so far; group g carries tile g, and is empty when
//   g >= tiles), consumed (Consume instructions run) and slots (3 entries).
//   instr(tiles, pc) is the program: Commit(0), Commit(1) (the prologue keeps STAGES - 1 tiles
//   in flight), then for each k < tiles the three instructions Wait, Consume(k), Commit(k + 2),
//   then Done. Commit(t) commits a group and, only when t < tiles, sets slots[t % 3] to
//   InFlight(t). Wait is cp.async.wait_group n with the __syncthreads after it: a blocking
//   guard that steps only when at most n groups are pending (committed - completed <= n).
//   Consume(k) is the MMA (the tensor-core matrix multiply-accumulate) that reads tile k's
//   slot. init: pc and the counters 0, slots Empty.
//   next(tiles, n, s, t, st) is one step labelled st: Run (the instruction at pc, as above), or
//   Complete, the environment, which may step at any time: the oldest pending group (number
//   completed) lands whole, in commit order, and when it is a real tile its slot becomes Ready.
//   safe(tiles, s) looks at the next instruction, instr(tiles, s.pc). If it is Consume(k):
//   slots[k % 3] == Ready(k) (read after write: no read before the copy lands). If it is
//   Commit(t) with 3 <= t < tiles: t - 3 < consumed (write after read: tile t - 3, whose slot
//   it reuses, was read already). Only the first half depends on n. In this one-block,
//   one-instruction-stream model the second half follows from program order alone (instr
//   puts Consume(t - 3) before Commit(t)); it checks the program text and forces a consumed
//   counter. The real write-after-read hazard is between warps, guarded by the __syncthreads,
//   and a single instruction stream cannot express it.
//   A run is tr and steps with tr.len() == steps.len() + 1, init(tr[0]), and steps[i] leading
//   from tr[i] to tr[i + 1].
//   1. pipeline_safe: with wait_group(STAGES - 2), every state of a run is safe. safe is not
//      inductive: you write the inductive invariant inv (its body is the hole). The
//      MILESTONEs are its three obligations and the induction.
//   2. wait2_unsafe: with wait_group(2) instead, give a run for tiles = 3 that ends unsafe.
//
// GUIDE
//   Entries R1–R6 and a worked combination W1: one per construct, each an experiment (toggle
//   its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   inv, pipeline_safe and wait2_unsafe below have a SKELETON: the order in which those entries
//   are used.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
pub enum Slot {
    Empty,
    InFlight(int),
    Ready(int),
}

pub enum Instr {
    Commit(int),
    Wait,
    Consume(int),
    Done,
}

pub enum Step {
    Run,
    Complete,
}

pub struct St {
    pub pc: int,
    pub committed: int,
    pub completed: int,
    pub consumed: int,
    pub slots: Seq<Slot>,
}

// MODELS: CUTLASS MmaMultistage (sm80): static int const kStages = Stages; (Stages = 3, Triton num_stages=3)
pub open spec fn stages() -> int {
    3
}

// MODELS: CUTLASS MmaMultistage::operator(): prologue `for (stage = 0; stage < Stages - 1; ++stage) { copy_tiles_and_advance(); cp_async_fence(); }`, then per k-tile `cp_async_wait<Stages - 2>(); __syncthreads(); warp_mma(...); copy_tiles_and_advance(); cp_async_fence();`
pub open spec fn instr(tiles: int, pc: int) -> Instr {
    if 0 <= pc < stages() - 1 {
        Instr::Commit(pc)
    } else if stages() - 1 <= pc < stages() - 1 + 3 * tiles {
        let k = (pc - (stages() - 1)) / 3;
        let phase = (pc - (stages() - 1)) % 3;
        if phase == 0 {
            Instr::Wait
        } else if phase == 1 {
            Instr::Consume(k)
        } else {
            Instr::Commit(k + stages() - 1)
        }
    } else {
        Instr::Done
    }
}

// MODELS: kernel entry: no cp.async group outstanding, shared-memory stages not yet written
pub open spec fn init(s: St) -> bool {
    &&& s.pc == 0
    &&& s.committed == 0
    &&& s.completed == 0
    &&& s.consumed == 0
    &&& s.slots == seq![Slot::Empty, Slot::Empty, Slot::Empty]
}

// MODELS: PTX ISA cp.async.commit_group; cp.async.wait_group N (wait until at most N of the most recent groups are pending; groups complete in commit order)
pub open spec fn next(tiles: int, n: int, s: St, t: St, st: Step) -> bool {
    match st {
        Step::Complete => s.completed < s.committed && t == St {
            completed: s.completed + 1,
            slots: if s.completed < tiles {
                s.slots.update(s.completed % stages(), Slot::Ready(s.completed))
            } else {
                s.slots
            },
            ..s
        },
        Step::Run => match instr(tiles, s.pc) {
            Instr::Commit(k) => t == St {
                pc: s.pc + 1,
                committed: s.committed + 1,
                slots: if k < tiles { s.slots.update(k % stages(), Slot::InFlight(k)) } else { s.slots },
                ..s
            },
            Instr::Wait => s.committed - s.completed <= n && t == St { pc: s.pc + 1, ..s },
            Instr::Consume(k) => t == St { pc: s.pc + 1, consumed: s.consumed + 1, ..s },
            Instr::Done => false,
        },
    }
}

// MODELS: the shared-memory hazards of a multistage mainloop, for one instruction stream: read after async write (warp_mma on a stage whose copy has not landed) and, in program order only, write after read (copy_tiles_and_advance into the stage of tile t - Stages before its MMA)
pub open spec fn safe(tiles: int, s: St) -> bool {
    match instr(tiles, s.pc) {
        Instr::Consume(k) => s.slots[k % stages()] == Slot::Ready(k),
        Instr::Commit(k) => stages() <= k < tiles ==> k - stages() < s.consumed,
        _ => true,
    }
}
// END SPEC

/* SKELETON · inv
  The inductive invariant: lemma_init_inv, lemma_next_inv and lemma_inv_safe below must all
  verify, and with the right inv they do with empty bodies (Verus unfolds inv, next and instr,
  and / and % by 3 need no lemma). So the whole work is choosing the conjuncts. One `&&&`
  conjunct per role; the formulas are yours. Write a first inv, run, and read the ✔/✘ tree
  under lemma_next_inv's `inv(tiles, t)`: each ✘ is a conjunct some step breaks from a state
  your inv allows and no run reaches. Add the conjunct that rules that state out.
    1. shape: what Seq::update needs to know about slots before a slot read means anything.
    2. counters: the sign and order facts about pc, completed and committed that init gives
       and every step keeps.
    3. program counter: committed and consumed as functions of pc. The prologue's two pcs
       on their own; from pc 2 on, the iteration k and the phase (Wait, Consume, Commit)
       come out of pc by / and % by 3.                                                   R1
    4. in flight: how many groups may be pending, by phase. The Wait guard's consequence
       holds from the Wait until the next Commit: that Commit needs it to keep the bound,
       and the Consume between them needs it to know its tile has landed.                R2
    5. slots: every recent real tile is in its slot, Ready when its group has completed,
       InFlight otherwise. Recent means the newest committed tile of its residue mod 3, a
       window just below committed: a forall in R3's shape, whose trigger is the slot
       read.                                                                         R3 W1
  Checkpoints (measured on the solution with every other body filled in, each conjunct
  dropped alone; try them on a copy with tools/check-file <copy>). Every error is
  "postcondition not satisfied". Without the shape, without either half of the counters
  (the pc fact or the completed/committed fact), or without either prologue conjunct: on
  lemma_next_inv's `inv(tiles, t)` only. Without the consumed formula: on lemma_inv_safe's
  `safe(tiles, s)` only. Without the committed formula, without the in-flight bound, or
  with the Wait phase's bound used in every phase: on both. Without the slot window bound:
  on lemma_next_inv only. Without the slots conjunct: on lemma_inv_safe only. The stub's
  `true` with everything else filled in: on lemma_inv_safe only (`true` is inductive and
  says nothing).
*/
spec fn inv(tiles: int, s: St) -> bool {
    &&& s.slots.len() == 3
    &&& 0 <= s.pc
    &&& 0 <= s.completed <= s.committed
    &&& s.pc == 0 ==> s.committed == 0 && s.consumed == 0
    &&& s.pc == 1 ==> s.committed == 1 && s.consumed == 0
    &&& s.pc >= 2 ==> {
        &&& s.committed == (s.pc - 2) / 3 + 2
        &&& s.consumed == (s.pc - 2) / 3 + if (s.pc - 2) % 3 == 2 { 1int } else { 0 }
        // WHY: after the Wait (phases 1 and 2) at most one group is pending, so the Commit
        // that follows leaves at most two.
        &&& s.committed - s.completed <= if (s.pc - 2) % 3 == 0 { 2int } else { 1 }
    }
    &&& forall|g: int| 0 <= g < s.committed && g < tiles && s.committed <= g + 3 ==>
        #[trigger] s.slots[g % 3] == if g < s.completed { Slot::Ready(g) } else { Slot::InFlight(g) }
}

// MILESTONE (optional: change or delete)
// Obligation 1: every initial state satisfies inv.
proof fn lemma_init_inv(tiles: int, s: St)
    requires
        init(s),
    ensures
        inv(tiles, s),
{
}

// MILESTONE (optional: change or delete)
// Obligation 2: every step of the safe program (wait_group(STAGES - 2)) keeps inv.
proof fn lemma_next_inv(tiles: int, s: St, t: St, st: Step)
    requires
        inv(tiles, s),
        next(tiles, stages() - 2, s, t, st),
    ensures
        inv(tiles, t),
{
    // WHY: empty. Verus unfolds next, splits on st and on instr's cases by itself; when inv is
    // too weak, find the failing case with `match st { … }` and an `assert(inv(tiles, t));`.
}

// MILESTONE (optional: change or delete)
// Obligation 3: inv implies safety.
proof fn lemma_inv_safe(tiles: int, s: St)
    requires
        inv(tiles, s),
    ensures
        safe(tiles, s),
{
}

// MILESTONE (optional: change or delete)
// The induction: inv holds at every position of a run.
proof fn lemma_inv_upto(tiles: int, tr: Seq<St>, steps: Seq<Step>, k: int)
    requires
        tr.len() == steps.len() + 1,
        init(tr[0]),
        forall|i: int| 0 <= i < steps.len() ==> next(tiles, stages() - 2, tr[i], tr[i + 1], #[trigger] steps[i]),
        0 <= k < tr.len(),
    ensures
        inv(tiles, tr[k]),
    decreases k,
{
    if k > 0 {
        lemma_inv_upto(tiles, tr, steps, k - 1);
        // WHY: the run's forall fires on the term steps[k - 1] that this call mentions.
        lemma_next_inv(tiles, tr[k - 1], tr[k], steps[k - 1]);
    }
}

/* SKELETON · pipeline_safe
  The induction milestone, then one assert forall.
  1. lemma_inv_upto(tiles, tr, steps, k): induction on k. k == 0 needs nothing: Verus gets
     inv(tr[0]) from init by unfolding both. For k > 0: the call at k - 1 (the induction
     hypothesis), then the step obligation from tr[k - 1] to tr[k] with label
     steps[k - 1].                                                                       R4
  2. The theorem: one `assert forall|i: int| 0 <= i < tr.len() implies safe(tiles, tr[i])
     by { … }` whose block calls lemma_inv_upto at i, then lemma_inv_safe on tr[i]. The
     second call is not needed once inv implies safe (Verus unfolds both), but while inv
     is too weak it keeps the error in lemma_inv_safe instead of here.                  R5
  Checkpoints (measured on the solution, each step deleted alone; try them on a copy with
  tools/check-file <copy>). In lemma_inv_upto, without the call at k - 1: "precondition
  not satisfied" at the step call, ✘ `inv(tiles, tmp%)` (tmp% is the argument tr[k - 1]);
  without the step call: "postcondition not satisfied" on `inv(tiles, tr[k])`. In the
  assert forall's block, without the lemma_inv_upto call: "precondition not satisfied" at
  the lemma_inv_safe call; with neither call: "assertion failed" on the assert forall;
  without only the lemma_inv_safe call: it still verifies. The theorem's empty body:
  "postcondition not satisfied".
*/
// BEGIN SPEC
proof fn pipeline_safe(tiles: int, tr: Seq<St>, steps: Seq<Step>)
    requires
        tr.len() == steps.len() + 1,
        init(tr[0]),
        forall|i: int| 0 <= i < steps.len() ==> next(tiles, stages() - 2, tr[i], tr[i + 1], #[trigger] steps[i]),
    ensures
        forall|i: int| 0 <= i < tr.len() ==> safe(tiles, #[trigger] tr[i]),
// END SPEC
{
    assert forall|i: int| 0 <= i < tr.len() implies safe(tiles, #[trigger] tr[i]) by {
        lemma_inv_upto(tiles, tr, steps, i);
        // WHY: not needed once inv implies safe, but it keeps a too-weak inv's error in
        // lemma_inv_safe instead of here.
        lemma_inv_safe(tiles, tr[i]);
    }
}

/* SKELETON · wait2_unsafe
  Plan the run on paper first: with wait_group(2), which instruction can now run before the
  copy it reads has landed? Follow instr from pc 0 for tiles = 3; no Complete step is
  needed.
  1. Name each state with `let`: s0 satisfies init, and each later state is built from the
     one before it exactly as next's Run arm for that instruction builds it, with struct
     update syntax `St { field: …, ..prev }`.                                            R6
  2. Return `(seq![s0, s1, …], seq![Step::Run, …])`. The frozen forall over positions and
     the last state's safe both unfold by themselves on literals.                        R6
  Checkpoints (measured on the solution; try them on a copy with tools/check-file <copy>).
  A state whose slots differ from what its step builds (a Commit that forgets the update,
  say): "postcondition not satisfied" on the forall over positions. A run that stops one
  state too early: "postcondition not satisfied" on `!safe(3, r.0.last())`.
*/
// BEGIN SPEC
proof fn wait2_unsafe() -> (r: (Seq<St>, Seq<Step>))
    ensures
        r.0.len() == r.1.len() + 1,
        init(r.0[0]),
        forall|i: int| 0 <= i < r.1.len() ==> next(3, 2, r.0[i], r.0[i + 1], #[trigger] r.1[i]),
        !safe(3, r.0.last()),
// END SPEC
{
    let s0 = St { pc: 0, committed: 0, completed: 0, consumed: 0, slots: seq![Slot::Empty, Slot::Empty, Slot::Empty] };
    let s1 = St { pc: s0.pc + 1, committed: s0.committed + 1, slots: s0.slots.update(0, Slot::InFlight(0)), ..s0 };
    let s2 = St { pc: s1.pc + 1, committed: s1.committed + 1, slots: s1.slots.update(1, Slot::InFlight(1)), ..s1 };
    // WHY: wait_group(2) passes with both prologue groups pending, so Consume(0) is next while
    // slot 0 still holds InFlight(0).
    let s3 = St { pc: s2.pc + 1, ..s2 };
    (seq![s0, s1, s2, s3], seq![Step::Run, Step::Run, Step::Run])
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Start from inv = shape + counters and let lemma_next_inv and lemma_inv_safe tell you what
    is missing. safe needs to know which tile is in which slot (R3, W1); that needs to know how
    many groups can still be pending (R2), which depends on where pc is in the loop (R1). The
    theorem is R4's induction inside R5's assert forall; the counterexample is R6's literal
    run.
H2. For pc >= 2 write k = (pc - 2) / 3 and phase = (pc - 2) % 3: committed == k + 2, consumed
    == k (+ 1 in phase 2), and committed - completed <= 2 in phase 0 but <= 1 after the Wait.
    pcs 0 and 1 have committed 0 and 1 and nothing consumed. The slots: for every real tile g
    among the last 3 committed, slots[g % 3] is Ready(g) or InFlight(g) by g < completed. The
    counterexample: Commit(0), Commit(1), then the Wait passes at once.
H3. inv(tiles, s):
      &&& s.slots.len() == 3
      &&& 0 <= s.pc
      &&& 0 <= s.completed <= s.committed
      &&& s.pc == 0 ==> s.committed == 0 && s.consumed == 0
      &&& s.pc == 1 ==> s.committed == 1 && s.consumed == 0
      &&& s.pc >= 2 ==> {
          &&& s.committed == (s.pc - 2) / 3 + 2
          &&& s.consumed == (s.pc - 2) / 3 + if (s.pc - 2) % 3 == 2 { 1int } else { 0 }
          &&& s.committed - s.completed <= if (s.pc - 2) % 3 == 0 { 2int } else { 1 } }
      &&& forall|g: int| 0 <= g < s.committed && g < tiles && s.committed <= g + 3 ==>
          #[trigger] s.slots[g % 3] == if g < s.completed { Slot::Ready(g) } else { Slot::InFlight(g) }
    lemma_inv_upto: if k > 0 { lemma_inv_upto(tiles, tr, steps, k - 1);
        lemma_next_inv(tiles, tr[k - 1], tr[k], steps[k - 1]); }
    wait2_unsafe: s1 and s2 are the two Commits (slots 0 and 1 become InFlight), s3 the Wait.
*/
