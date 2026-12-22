// H123 | FR-FCFS with a starvation cap | 30-60 min | inductive invariant design, counterexample to induction, invariant indexed by queue position, sequence removal, pairwise order, induction over a run, bounded response as safety, milestones, DRAM scheduling, memory hierarchy
// GOAL
//   A DRAM bank keeps one row open in its row buffer; a request to that row is a row HIT and is
//   cheap to serve. The controller holds a queue q of at most Q = 4 pending requests
//   Req(id, row, arrival), oldest first: id is a label that nothing in the proof uses, row is one
//   of ROWS = 8 rows (Row: an int in 0..7), and arrival is the cycle the request came in. Time is
//   a nat cycle counter now, and the state is Ctl(now, openRow, q). FR-FCFS (first-ready,
//   first-come first-served) serves row hits first and otherwise the oldest request. Plain FR-FCFS
//   can starve a request to another row behind a stream of hits, so this controller adds a
//   starvation cap: once the oldest request's AGE (now - arrival, an int, since nat minus nat is an
//   int in Dafny, so a bound on it may be negative) reaches STARVE = 6 cycles, it is served first.
//   DRAM timing is abstracted away: one request is served per cycle, with no tRCD (the delay from
//   opening a row to reading it), tRP (the time to close, or precharge, a row) or tRAS (the
//   minimum time a row stays open); the cycle counts are scaled-down, not real DDR4/HBM values.
//   There are two events. Arrive(id, row), when |q| < Q, appends Req(id, row, now), and
//   time does not pass. Cycle, when q is nonempty, serves the request at index j = Pick(s): q[0]
//   if its age is at least STARVE, else the oldest row hit (FirstHit(q, openRow), which is |q|
//   when there is none), else q[0]. The served request leaves the queue (q[..j] + q[j + 1..]), its
//   row becomes openRow, and now increases by 1. Enabled(s, e) says when event e may happen and
//   Next(s, e) is the next state. A run applies events evs in order: Runs(s, evs) says each is
//   enabled where it happens, and After(s, evs) is the final state. Safe(s): every queued request
//   has age at most STARVE + Q - 2 = 8 (a bounded response stated as a safety property; the bound
//   is tight, though that is not proved here). Prove NoStarvation: Safe holds after every run from
//   an empty queue at cycle 0, with any row open. Safe is not inductive: design the inductive
//   invariant Inv (its body is the hole). The milestones are InvInit, InvNext, InvSafe and InvRun
//   (Inv holds after any run from a state where it holds). NoStarvation and InvRun are marked
//   {:induction false} so that Dafny tries no induction of its own: the run induction is yours.
//
// GUIDE
//   Entries R1–R5, W1: one per construct, each an experiment (toggle its step, see the error it
//   fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The two SKELETONs below (Inv, NoStarvation) give the order in which those entries are used;
//   the milestones InvInit, InvNext, InvSafe and InvRun are covered inside them.

// BEGIN SPEC
const Q: int := 4
const STARVE: int := 6
const ROWS: int := 8
type Row = r: int | 0 <= r < ROWS

datatype Req = Req(id: int, row: Row, arrival: nat)
datatype Ctl = Ctl(now: nat, openRow: Row, q: seq<Req>)
datatype Event = Arrive(id: int, row: Row) | Cycle

// The index of the oldest request to row, or |q| if there is none.
ghost function FirstHit(q: seq<Req>, row: Row): (j: nat)
  ensures j <= |q|
  decreases |q|
{
  if q == [] then 0 else if q[0].row == row then 0 else 1 + FirstHit(q[1..], row)
}

// The starvation cap first, then the oldest row hit, then the oldest request.
ghost function Pick(s: Ctl): (j: nat)
  requires |s.q| > 0
  ensures j < |s.q|
{
  if s.now - s.q[0].arrival >= STARVE then 0
  else if FirstHit(s.q, s.openRow) < |s.q| then FirstHit(s.q, s.openRow)
  else 0
}

ghost predicate Enabled(s: Ctl, e: Event)
{
  match e
  case Arrive(_, _) => |s.q| < Q
  case Cycle => |s.q| > 0
}

// Arrive queues the request at the back; Cycle serves one request, opens its row, ticks the clock.
ghost function Next(s: Ctl, e: Event): Ctl
  requires Enabled(s, e)
{
  match e
  case Arrive(id, row) => s.(q := s.q + [Req(id, row, s.now)])
  case Cycle =>
    var j := Pick(s);
    Ctl(s.now + 1, s.q[j].row, s.q[..j] + s.q[j + 1..])
}

// A run applies evs in order. Runs: every event is enabled where it happens. After: the end state.
ghost predicate Runs(s: Ctl, evs: seq<Event>)
  decreases |evs|
{
  evs == [] || (Enabled(s, evs[0]) && Runs(Next(s, evs[0]), evs[1..]))
}

ghost function After(s: Ctl, evs: seq<Event>): Ctl
  requires Runs(s, evs)
  decreases |evs|
{
  if evs == [] then s else After(Next(s, evs[0]), evs[1..])
}

// No queued request has waited more than STARVE + Q - 2 cycles.
ghost predicate Safe(s: Ctl)
{
  forall k :: 0 <= k < |s.q| ==> s.now - s.q[k].arrival <= STARVE + Q - 2
}
// END SPEC

/* SKELETON · Inv
  Inv is yours. Write one conjunct per line (&& at the start of each), so that an error's related
  location points at the one that fails. No binder needs a type: every quantifier ranges over
  queue indices, ints guarded by 0 <= k < |s.q|. Find the conjuncts from counterexamples to
  induction (CTIs, R1): start from Safe's bound, run InvNext, and read the related location of its
  error. It names the conjunct that some step breaks from a state your Inv allows but no run
  reaches. Ask which step, and what fact about the old state rules that state out; add it as a
  new conjunct, and repeat. The solution has four conjuncts, with these roles:
    1. the age bound, strengthened by queue position. Safe's plain bound is not inductive; its
       CTI is a step where the cap fires. The bound you need follows from that CTI and Safe.    R2
       To check its constant, take the step where the cap does not fire: how old can a request
       be one cycle later, and what is the largest index it can then be at?
    2. the queue's arrival order, in the form that lets q[0]'s age bound every request's age,
       which the step where the cap does not fire needs (Cycle may then serve any index j). R3, R4
    3. and 4. two facts that say nothing about ages, which conjuncts 2 and 1 need to survive a
       step. Find them from the failing step: for one, ask what Arrive appends and whether that
       keeps conjunct 2; for the other, ask how large the index k of a request that does not
       move can be when the cap does not fire.                                                  R1
  Each conjunct holds in the start state (nothing queued), and then InvInit, InvNext and InvSafe
  all verify with EMPTY bodies: the work is finding the conjuncts.
  Checkpoints, with the milestones' bodies empty and InvRun and NoStarvation from the solution.
  The stub Inv = true: one error, "a postcondition could not be proved on this return path" at
  InvSafe's `{`, related location Safe's body. The first guess, Inv = Safe's bound alone: one
  error, the same message at InvNext's `{`, related location your bound line. With conjuncts 2–4
  and Safe's bound in place of conjunct 1: the same error, related location the bound line. With
  conjunct 1 alone: the same error, related location conjunct 1. Without conjunct 2, or with it
  written for neighbours only (k and k + 1): the same error, related location conjunct 1.
  Without the conjunct that keeps 2 through Arrive: the same error, related location conjunct 2.
  Without the other one of 3 and 4: the same error, related location conjunct 1.
  Try a checkpoint on a copy: tools/check-file <copy>.
*/

ghost predicate Inv(s: Ctl)
{
  // WHY: the per-position bound; the plain bound breaks when q[0] leaves and the rest move up.
  && (forall k :: 0 <= k < |s.q| ==> s.now - s.q[k].arrival <= STARVE + Q - 2 - k)
  // WHY: every pair, so the front's age bounds every age; neighbours only would need induction.
  && (forall i, k :: 0 <= i < k < |s.q| ==> s.q[i].arrival <= s.q[k].arrival)
  && (forall k :: 0 <= k < |s.q| ==> s.q[k].arrival <= s.now)
  && |s.q| <= Q
}

// MILESTONE (optional: change or delete)
lemma InvInit(row: Row)
  ensures Inv(Ctl(0, row, []))
{
}

// MILESTONE (optional: change or delete)
lemma InvNext(s: Ctl, e: Event)
  requires Inv(s) && Enabled(s, e)
  ensures Inv(Next(s, e))
{
}

// MILESTONE (optional: change or delete)
lemma InvSafe(s: Ctl)
  requires Inv(s)
  ensures Safe(s)
{
}

/* SKELETON · NoStarvation
  1. Inv holds after any run from a state where it holds: the milestone InvRun, by induction on
     evs (R5). It is stated for EVERY Inv state, not only the start state: after one event the
     queue is no longer empty, so a hypothesis about the start state says nothing there. If
     evs != [], call InvNext(s, evs[0]) and then InvRun on Next(s, evs[0]) and evs[1..]. Keep
     its decreases |evs|: Dafny's default measure starts with s, which an event does not make
     smaller.                                                                                 R5
  2. NoStarvation's body: InvInit at row, then InvRun from Ctl(0, row, []), then InvSafe at the
     final state After(Ctl(0, row, []), evs).                                                 W1
  Checkpoints, with the solution's Inv. Empty NoStarvation body (the stub): "a postcondition
  could not be proved on this return path" at its `{`. Without the InvRun call: four errors, "a
  precondition for this call could not be proved" at the InvSafe call, one per conjunct of Inv
  as related location. Without InvRun's recursive call: four errors, "a postcondition could not
  be proved on this return path" at its if, one per conjunct. Without decreases |evs|: "cannot
  prove termination; try supplying a decreases clause" at the recursive call. Without the
  InvInit, InvNext or InvSafe call: still verifies. Dafny never looks into a lemma's body at a
  call; here the verifier proves Inv at the start state, Inv after one event, and Safe from Inv
  by reading Inv's body, the same automatic proofs that let those milestones verify with empty
  bodies. Keep the calls: they say what each step of the proof is.
  Try a checkpoint on a copy: tools/check-file <copy>.
*/

// MILESTONE (optional: change or delete)
lemma {:induction false} InvRun(s: Ctl, evs: seq<Event>)
  requires Inv(s) && Runs(s, evs)
  ensures Inv(After(s, evs))
  decreases |evs|
{
  if evs != [] {
    InvNext(s, evs[0]);
    InvRun(Next(s, evs[0]), evs[1..]);
  }
}

// BEGIN SPEC
lemma {:induction false} NoStarvation(row: Row, evs: seq<Event>)
  requires Runs(Ctl(0, row, []), evs)
  ensures Safe(After(Ctl(0, row, []), evs))
// END SPEC
{
  InvInit(row);
  InvRun(Ctl(0, row, []), evs);
  InvSafe(After(Ctl(0, row, []), evs));
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The work is Inv (R1). Begin with Safe's bound, run InvNext, and strengthen Inv at each
    counterexample to induction. The bound must depend on the queue position (R2); the case
    where the cap does not fire needs the arrival order (R3, R4). NoStarvation is W1: the run
    induction of R5, called once at the start state.
H2. Why the bound works, with B = STARVE + Q - 2. When the cap fires, q[0] leaves and every
    request at index k + 1 moves to k and ages one cycle, so "age <= B - (k + 1)" at k + 1 gives
    "age <= B - k" at k. When it does not fire, q[0] is younger than STARVE, so by the arrival
    order every request is; one cycle later each is at most STARVE old. That is within B - k for
    every k <= Q - 2. A request before the served j keeps its index k < j < |q|, and one after j
    moves forward to k <= |q| - 2; either way k <= Q - 2 needs |q| <= Q in Inv. Arrive puts a
    request of age 0 at index |q| < Q, within B - |q|. The arrival order survives Arrive only if
    no queued request arrived after now.
H3. Inv: && (forall k :: 0 <= k < |s.q| ==> s.now - s.q[k].arrival <= STARVE + Q - 2 - k)
         && (forall i, k :: 0 <= i < k < |s.q| ==> s.q[i].arrival <= s.q[k].arrival)
         && (forall k :: 0 <= k < |s.q| ==> s.q[k].arrival <= s.now)
         && |s.q| <= Q
    InvRun: if evs != [] { InvNext(s, evs[0]); InvRun(Next(s, evs[0]), evs[1..]); }
*/
