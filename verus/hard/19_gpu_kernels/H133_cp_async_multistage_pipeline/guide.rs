/* Guide for H133 (Three-stage cp.async pipeline is safe).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment. Verus checks saved files: keep the
  "Watch Verus" task running (or press Cmd+Shift+B) and errors show in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/) and save:
    the error that the step fixes appears. cheatsheet.md lists, for every step, the error you
    should see.
  - A line starting `// ? ` is a probe: uncomment it and save. A probe `assert(F);` asks "do you know
    F here?" (it verifies: yes; it fails: not yet). Other probes are broken alternatives that show
    an error on purpose.
  - When a postcondition or overflow check fails, the ✔/✘ tree under the error (--expand-errors)
    shows which part the verifier could not prove.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file verus/hard/19_gpu_kernels/H133_cp_async_multistage_pipeline/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus H133` runs every experiment and prints what it says.
  - To try a SKELETON checkpoint, edit a copy of problem.rs or solution.rs and run
    `tools/check-file <copy>` on it (the learner's settings, without the frozen-spec check).
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a write-ahead log whose
entries live in a ring of 4 cells and are flushed in order).
Assumed: Verus basics (spec fn, proof fn, requires/ensures, if/else, match, Seq, structs and
enums), and H078's state machine with an invariant you write, struct update syntax, a Step
enum of labels and a counterexample run.
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------

// Metronome: a program that alternates Tick (even pc) and Tock (odd pc) and counts each.
pub struct Metro {
    pub pc: int,
    pub ticks: int,
    pub tocks: int,
}

pub open spec fn metro_next(s: Metro, t: Metro) -> bool {
    t == Metro {
        pc: s.pc + 1,
        ticks: if s.pc % 2 == 0 { s.ticks + 1 } else { s.ticks },
        tocks: if s.pc % 2 == 1 { s.tocks + 1 } else { s.tocks },
    }
}

// Gate: a door lets people into a room. Its program repeats two instructions: at an even pc,
// Check, a blocking guard that steps only while at most cap people are inside; at an odd pc,
// Admit one person. People leave at any time (Leave, a step of the environment).
pub struct Gate {
    pub pc: int,
    pub inside: int,
}

pub enum GateStep {
    Run,
    Leave,
}

pub open spec fn gate_next(cap: int, s: Gate, t: Gate, st: GateStep) -> bool {
    match st {
        GateStep::Leave => s.inside > 0 && t == Gate { inside: s.inside - 1, ..s },
        GateStep::Run => if s.pc % 2 == 0 {
            s.inside <= cap && t == Gate { pc: s.pc + 1, ..s }
        } else {
            t == Gate { pc: s.pc + 1, inside: s.inside + 1 }
        },
    }
}

// The property: the room never holds more than 2.
pub open spec fn roomy(s: Gate) -> bool {
    s.inside <= 2
}

// A run: tr[0] is the empty room at pc 0, and steps[i] leads from tr[i] to tr[i + 1].
pub open spec fn gate_run(cap: int, tr: Seq<Gate>, steps: Seq<GateStep>) -> bool {
    &&& tr.len() == steps.len() + 1
    &&& tr[0].pc == 0 && tr[0].inside == 0
    &&& forall|i: int| 0 <= i < steps.len() ==> gate_next(cap, tr[i], tr[i + 1], #[trigger] steps[i])
}

// Log: entry e of an append-only log is kept in cell e % 4 of a ring of 4, so appending entry n
// overwrites the cell of entry n - 4.
pub struct Log {
    pub n: int,
    pub ring: Seq<int>,
}

pub open spec fn log_append(s: Log, t: Log) -> bool {
    t == Log { n: s.n + 1, ring: s.ring.update(s.n % 4, s.n) }
}

// Wal (for W1): the same ring, whose cells are Dirty until a background flusher, the
// environment, writes them to disk in order. Append waits while all 4 cells are dirty.
pub enum Cell {
    Blank,
    Dirty(int),
    Clean(int),
}

pub enum WalStep {
    Append,
    Flush,
}

pub struct Wal {
    pub n: int,
    pub flushed: int,
    pub cells: Seq<Cell>,
}

pub open spec fn wal_next(s: Wal, t: Wal, st: WalStep) -> bool {
    match st {
        WalStep::Append => s.n - s.flushed < 4
            && t == Wal { n: s.n + 1, cells: s.cells.update(s.n % 4, Cell::Dirty(s.n)), ..s },
        WalStep::Flush => s.flushed < s.n
            && t == Wal { flushed: s.flushed + 1, cells: s.cells.update(s.flushed % 4, Cell::Clean(s.flushed)), ..s },
    }
}

// ==== Part R ==================================================================================

// R1 · `/` and `%` by a LITERAL in an invariant change the CONTEXT for free: the verifier knows
// x == 2 * (x / 2) + x % 2 and 0 <= x % 2 < 2 by itself, so a program counter decodes into an
// iteration (pc / 2) and a phase (pc % 2) with no lemma. A counter written as a function of pc
// is the step: it says how many of each instruction have run.
pub open spec fn r1_inv(s: Metro) -> bool {
    &&& 0 <= s.pc
    &&& s.ticks == (s.pc + 1) / 2  // ◀ R1
    &&& s.tocks == s.pc / 2  // ◀ R1
}

proof fn r1_step(s: Metro, t: Metro)
    requires
        r1_inv(s),
        metro_next(s, t),
    ensures
        r1_inv(t),
        t.pc % 2 == 1 ==> t.ticks == t.tocks + 1,
{
    // ? assert(s.pc >= 1 ==> (s.pc - 1) / 2 + 1 == (s.pc + 1) / 2);
    // ? assert(s.pc == 2 * (s.pc / 2) + s.pc % 2);
}

// R2 · a PHASE conjunct, `pc % 2 == 1 ==> inside <= 1`, changes the GOAL LIST. A blocking guard
// (Check) is a fact at ONE step; the step that needs it (Admit) comes later, and the environment
// (Leave) may step in between. Only the invariant carries the guard's consequence across, so it
// holds exactly in the phases from the guard up to its use. Without it, the step lemma meets an
// Admit with 2 inside, which no run reaches.
pub open spec fn r2_inv(s: Gate) -> bool {
    &&& 0 <= s.inside
    &&& roomy(s)
    &&& s.pc % 2 == 1 ==> s.inside <= 1  // ◀ R2
}

proof fn r2_step(s: Gate, t: Gate, st: GateStep)
    requires
        r2_inv(s),
        gate_next(1, s, t, st),
    ensures
        r2_inv(t),
{
    // ? assert(st is Run && s.pc % 2 == 0 ==> t.inside <= 1);
}

// R3 · a RING WINDOW forall, `forall|e| lo <= e < n && n <= e + 4 ==> #[trigger] ring[e % 4] == e`,
// changes the CONTEXT: it says which entry each cell holds. The trigger may be the cell read
// ring[e % 4] itself (% by a literal is allowed in a trigger). Only the last 4 entries are still
// there, so the window bound n <= e + 4 is the step: without it the forall claims entry n - 4 is
// still in the cell that append n just overwrote.
pub open spec fn r3_inv(s: Log) -> bool {
    &&& s.ring.len() == 4
    &&& 0 <= s.n
    &&& forall|e: int| 0 <= e < s.n
        && s.n <= e + 4  // ◀ R3
        ==> #[trigger] s.ring[e % 4] == e
}

proof fn r3_step(s: Log, t: Log)
    requires
        r3_inv(s),
        log_append(s, t),
    ensures
        r3_inv(t),
{
    // ? assert(t.ring[s.n % 4] == s.n);
    // ? assert(s.n >= 4 ==> t.ring[(s.n - 4) % 4] != s.n - 4);
}

// R4 · a recursive proof fn with `decreases k` is INDUCTION over the positions of a run (as in
// H078). The call at k - 1 changes the CONTEXT: the invariant at tr[k - 1] is known, and the step
// lemma carries it to tr[k]. The run's forall is triggered on steps[i], and the step lemma's call
// mentions steps[k - 1], which fires it. k == 0 needs nothing here: Verus unfolds r2_inv at the
// initial state by itself.
proof fn r4_upto(tr: Seq<Gate>, steps: Seq<GateStep>, k: int)
    requires
        gate_run(1, tr, steps),
        0 <= k < tr.len(),
    ensures
        r2_inv(tr[k]),
    decreases k,
{
    if k > 0 {
        r4_upto(tr, steps, k - 1);  // ◀ R4
        r2_step(tr[k - 1], tr[k], steps[k - 1]);  // ◀ R4
    }
}

// R5 · `assert forall|i: int| R(i) implies Q(i) by { lemma(i); }` changes the CONTEXT: a lemma
// about one position becomes a fact about every position. Inside the block i is arbitrary and
// R(i) is known.
proof fn r5_all(tr: Seq<Gate>, steps: Seq<GateStep>)
    requires
        gate_run(1, tr, steps),
    ensures
        forall|i: int| 0 <= i < tr.len() ==> roomy(#[trigger] tr[i]),
{
    assert forall|i: int| 0 <= i < tr.len() implies roomy(#[trigger] tr[i]) by {
        r4_upto(tr, steps, i);  // ◀ R5
    }
}

// R6 · a CONCRETE RUN that ends unsafe: name each state with `let`, built from the one before
// exactly as the step builds it (struct update syntax), and return seq! literals. The verifier
// reads a literal entry by entry, so the run's forall and the last state's property need no
// help. With cap 2 the Check lets a third person in.
proof fn r6_overfull() -> (r: (Seq<Gate>, Seq<GateStep>))
    ensures
        gate_run(2, r.0, r.1),
        !roomy(r.0.last()),
{
    let s0 = Gate { pc: 0, inside: 0 };
    let s1 = Gate { pc: s0.pc + 1, ..s0 };
    let s2 = Gate { pc: s1.pc + 1, inside: s1.inside + 1 };
    let s3 = Gate { pc: s2.pc + 1, ..s2 };
    let s4 = Gate { pc: s3.pc + 1, inside: s3.inside + 1 };
    let s5 = Gate { pc: s4.pc + 1, ..s4 };
    let s6 = Gate { pc: s5.pc + 1, inside: s5.inside + 1 };
    // ? assert(gate_next(2, s4, s5, GateStep::Run));
    // ? assert(gate_next(1, s4, s5, GateStep::Run));
    (seq![s0, s1, s2, s3, s4, s5, s6], seq![GateStep::Run, GateStep::Run, GateStep::Run, GateStep::Run, GateStep::Run, GateStep::Run])
}

// ==== Part W ==================================================================================

// W1 · R3 + the environment: a ring whose cells change state when the environment flushes them,
// oldest first. The window forall now says Clean or Dirty by whether the entry is flushed. Flush
// writes cell flushed % 4, which is right only while entry `flushed` is still in the window: the
// bound n - flushed <= 4 says so. Append's guard gives it at Append; only the invariant gives it
// at Flush. Each marked conjunct is a step.
pub open spec fn w1_inv(s: Wal) -> bool {
    &&& s.cells.len() == 4  // ◀ W1
    &&& 0 <= s.flushed <= s.n
    &&& s.n - s.flushed <= 4  // ◀ W1
    &&& forall|e: int| 0 <= e < s.n && s.n <= e + 4 ==>
        #[trigger] s.cells[e % 4] == if e < s.flushed { Cell::Clean(e) } else { Cell::Dirty(e) }
}

proof fn w1_step(s: Wal, t: Wal, st: WalStep)
    requires
        w1_inv(s),
        wal_next(s, t, st),
    ensures
        w1_inv(t),
        st is Append ==> t.cells[s.n % 4] == Cell::Dirty(s.n),
{
}

} // verus!
