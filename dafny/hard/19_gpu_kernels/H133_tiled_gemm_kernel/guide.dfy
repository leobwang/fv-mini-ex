/* Guide for H133 (Shared-memory tiled GEMM kernel equals naive GEMM).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/19_gpu_kernels/H133_tiled_gemm_kernel/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny H133` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: the entries combined on a day of bus fares (no shared tiles, no matrices).
Assumed: Dafny basics (lemmas with `requires`/`ensures`, datatypes, sets and set comprehensions,
sequences, recursive functions, helper lemmas called from a proof).
*/
module H133Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A painting crew of N = 90 workers. An Op is (who, cell, store): which worker, which cell, a
  // store (paint) or a load (inspect). Two Ops Clash when different workers touch the same cell
  // and at least one stores; a set of Ops is Clean when no two of them clash. In the paint
  // phase worker t paints its own cell Mine(t) = t; in the check phase worker t inspects its
  // neighbour's cell Next(t) = t + 1. Each phase alone is Clean; run together, they are not.
  const N: int := 90

  datatype Op = Op(who: int, cell: int, store: bool)

  predicate Clash(x: Op, y: Op) { x.who != y.who && x.cell == y.cell && (x.store || y.store) }

  ghost predicate Clean(ops: set<Op>) { forall x, y :: x in ops && y in ops ==> !Clash(x, y) }

  function Mine(t: int): int { t }
  function Next(t: int): int { t + 1 }

  ghost function PaintStep(): set<Op> { set t | 0 <= t < N :: Op(t, Mine(t), true) }
  ghost function CheckStep(): set<Op> { set t | 0 <= t < N - 1 :: Op(t, Next(t), false) }

  // A bus company. f[i] is passenger i's fare, and Fares(f, n) the total of the first n fares.
  // Passengers board in order, SEATS = 12 to a bus: seat k of bus b holds passenger
  // Pass(b, k) = b * SEATS + k, who pays Board(f, b, k), or 0 if the seat is empty (past the
  // last passenger). Bus(f, b) is bus b's seat list, opaque. Day(f, b) is what the first b
  // buses take, each bus counted seat by seat, Buses(n) is the number of buses n passengers
  // need, and Riders(f) is the set of (passenger, fare paid) pairs of a day.
  const SEATS: int := 12

  function Fares(f: seq<int>, n: int): int
    requires 0 <= n <= |f|
    decreases n
  {
    if n == 0 then 0 else Fares(f, n - 1) + f[n - 1]
  }

  function Min(x: int, y: int): int { if x < y then x else y }

  function Pass(b: int, k: int): int { b * SEATS + k }

  function Board(f: seq<int>, b: int, k: int): int
    requires b >= 0 && 0 <= k < SEATS
  {
    if Pass(b, k) < |f| then f[Pass(b, k)] else 0
  }

  opaque function Bus(f: seq<int>, b: int): seq<int>
    requires b >= 0
    ensures |Bus(f, b)| == SEATS
  {
    seq(SEATS, k requires 0 <= k < SEATS => Board(f, b, k))
  }

  function Day(f: seq<int>, b: int): int
    requires b >= 0
    decreases b
  {
    if b == 0 then 0 else Day(f, b - 1) + Fares(Bus(f, b - 1), SEATS)
  }

  function Buses(n: int): int { (n + SEATS - 1) / SEATS }

  ghost function Riders(f: seq<int>): set<(int, int)> {
    set b, k | 0 <= b < Buses(|f|) && 0 <= k < SEATS && Pass(b, k) < |f| :: (Pass(b, k), Bus(f, b)[k])
  }

  // ==== Part R ===============================================================================

  // R1 · `assert Op(…) in S;` (a witness) changes the CONTEXT. A goal `!Clean(S)` is "some pair
  // of S clashes", and the verifier never invents the pair. Asserting that two Ops are members
  // puts them in the context, and the clash and the negated forall then follow by themselves.
  // Write each Op exactly as the comprehension builds it, with the named cell function: the same
  // value as plain numbers may not be found.
  lemma R1_witness()
    ensures !Clean(PaintStep() + CheckStep())
  {
    // ? assert Op(0, 1, false) in CheckStep();
    assert Op(0, Next(0), false) in CheckStep();   // ◀ R1
    assert Op(1, Mine(1), true) in PaintStep();    // ◀ R1
  }

  // R2 · `reveal Bus();` on an opaque seq comprehension changes the CONTEXT. Before it, the
  // verifier knows only Bus's signature and ensures: the length, not a single seat. After it,
  // every seat is known, with no further step.
  lemma R2_seat(f: seq<int>, b: int, k: int)
    requires b >= 0 && 0 <= k < SEATS
    ensures Bus(f, b)[k] == Board(f, b, k)
  {
    // ? assert |Bus(f, b)| == SEATS;
    // ? assert Bus(f, b)[k] == Board(f, b, k);
    reveal Bus();   // ◀ R2
  }

  // R3 · `/` and `%` by a constant change nothing you must prove: a position b * SEATS + k with
  // 0 <= k < SEATS splits back into b and k with no step, and i / SEATS, i % SEATS rebuild i.
  lemma R3_decode(b: int, k: int, i: int)
    requires b >= 0 && 0 <= k < SEATS && i >= 0
  {
    // ? assert Pass(b, k) / SEATS == b;
    // ? assert Pass(b, k) % SEATS == k;
    // ? assert Pass(i / SEATS, i % SEATS) == i;
    // ? assert 0 <= i % SEATS < SEATS;
  }

  // R4 · `{:induction false}` with a recursive call on a smaller int changes the CONTEXT. With
  // the attribute, the lemma's own ensures at a smaller argument is known only where the body
  // calls it: the call is the induction hypothesis, and `decreases n` its termination measure.
  lemma {:induction false} R4_nonneg(f: seq<int>, n: int)
    requires 0 <= n <= |f|
    requires forall i :: 0 <= i < |f| ==> f[i] >= 0
    ensures Fares(f, n) >= 0
    decreases n
  {
    if n > 0 {
      // ? assert Fares(f, n - 1) >= 0;
      R4_nonneg(f, n - 1);   // ◀ R4
    }
  }

  // R5 · a clamped bound `Min(n, |f|)` changes the GOAL. Every application Fares(f, n) adds the
  // goal 0 <= n <= |f|, so a statement about a position that may pass the end is not even
  // well-formed. Clamped to |f| it holds for every n >= 0, and the clamped total grows by the
  // next fare, or by 0 past the end, with no step.
  lemma R5_clamp(f: seq<int>, n: int)
    requires n >= 0
    ensures Fares(f, Min(n + 1, |f|)) == Fares(f, Min(n, |f|)) + (if n < |f| then f[n] else 0)
  {
    // ? var bad := Fares(f, n + 1);
    // ? assert 0 <= Min(n + 1, |f|) <= |f|;
  }

  // R6 · a lemma call `R2_seat(f, b, k);` changes the CONTEXT: its ensures at (f, b, k) becomes
  // known. With an opaque function this is how one seat's value gets into another proof, where
  // the verifier would otherwise see Bus(f, b)[k] as an unknown number.
  lemma R6_paid(f: seq<int>, b: int, k: int)
    requires b >= 0 && 0 <= k < SEATS
    requires forall i :: 0 <= i < |f| ==> f[i] >= 0
    ensures Bus(f, b)[k] >= 0
  {
    R2_seat(f, b, k);   // ◀ R6
  }

  // R7 · a ceil-div count `(n + SEATS - 1) / SEATS` changes nothing you must prove: division by
  // a constant is linear arithmetic. Buses(n) buses seat at least n passengers, so clamping
  // their seats to n gives n.
  lemma R7_buses(n: int)
    requires n >= 0
    ensures Min(Buses(n) * SEATS, n) == n
  {
    // ? assert Buses(n) * SEATS >= n;
    // ? assert Buses(n) * SEATS < n + SEATS;
  }

  // R8 · `forall i | R(i) ensures T(i) in S { L(w(i)); }` changes the CONTEXT. To show a value
  // is in a set comprehension the verifier needs the comprehension's term at a witness (here
  // (Pass(b, k), Bus(f, b)[k]) at b = i / SEATS, k = i % SEATS). A lemma call at the witness
  // whose ensures mentions that term supplies it, and the value too. The converse ("nothing
  // else is in the set") then needs no step: two members with the same passenger come from the
  // same seat, which is linear arithmetic.
  lemma R8_aboard(f: seq<int>)
    ensures forall i :: 0 <= i < |f| ==> (i, f[i]) in Riders(f)
    ensures forall i, v :: (i, v) in Riders(f) ==> 0 <= i < |f| && v == f[i]
  {
    forall i | 0 <= i < |f| ensures (i, f[i]) in Riders(f) { R2_seat(f, i / SEATS, i % SEATS); }   // ◀ R8
  }

  // ==== Part W ===============================================================================

  // W1 · R4 + R5 + R6: the first j seats of bus b take the fares from the clamped first seat of
  // the bus to the clamped seat j. Induction on j: the recursive call at j - 1, and the value of
  // seat j - 1 (opaque, so R6). That it is the fare or 0, and that the clamp moves by one or
  // stays, need no step (R5).
  lemma {:induction false} W1_bus(f: seq<int>, b: int, j: int)
    requires b >= 0 && 0 <= j <= SEATS
    ensures Fares(Bus(f, b), j) == Fares(f, Min(b * SEATS + j, |f|)) - Fares(f, Min(b * SEATS, |f|))
    decreases j
  {
    if j > 0 {
      W1_bus(f, b, j - 1);   // ◀ W1
      R2_seat(f, b, j - 1);  // ◀ W1
    }
  }

  // W2 · R4 + W1: the first b buses take the fares up to the clamped seat count. Induction on
  // b: the recursive call at b - 1, then W1 at bus b - 1 with every seat (j = SEATS).
  lemma {:induction false} W2_buses(f: seq<int>, b: int)
    requires b >= 0
    ensures Day(f, b) == Fares(f, Min(b * SEATS, |f|))
    decreases b
  {
    if b > 0 {
      W2_buses(f, b - 1);         // ◀ W2
      W1_bus(f, b - 1, SEATS);    // ◀ W2
    }
  }

  // W3 · R7 + W2: all Buses(|f|) buses take every fare: W2 at b = Buses(|f|).
  lemma W3_day(f: seq<int>)
    ensures Day(f, Buses(|f|)) == Fares(f, |f|)
  {
    // ? assert Min(Buses(|f|) * SEATS, |f|) == |f|;
    W2_buses(f, Buses(|f|));   // ◀ W3
  }
}
