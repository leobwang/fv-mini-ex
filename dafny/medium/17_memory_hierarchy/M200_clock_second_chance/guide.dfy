/* Guide for M200 (CLOCK eviction).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal:
      tools/check-file dafny/medium/17_memory_hierarchy/M200_clock_second_chance/guide.dfy
    verifies the file as it stands; `tools/guide_sync.py -v dafny M200` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (seats round a table).
Assumed: Dafny basics (methods, `requires`/`ensures`, `while` and `for` loops with invariants,
arrays, `if`).
*/
module M200Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // SEATS = 5 seats round a table, numbered 0..4. Seat(s, e) is the seat e places to the left of
  // seat s, wrapping from seat 4 back to seat 0. It is meant for 0 <= s < SEATS and
  // 0 <= e <= SEATS, where it wraps at most once, so a case split does what % would do.
  const SEATS: int := 5

  function Seat(s: int, e: int): int
  {
    if s + e < SEATS then s + e else s + e - SEATS
  }

  // ==== Part R ===============================================================================

  // R1 · `old(a[j])` and a frame invariant change the CONTEXT at the loop head. `old(a[j])` is
  // a[j] when the method started. A loop that writes a makes the verifier forget EVERY cell of a
  // at the loop head, including cells the loop never writes. An invariant that says "the cells
  // not written yet still hold their old value" gives them back.
  method R1_zero(a: array<int>, m: int)
    requires 0 <= m <= a.Length
    modifies a
    ensures forall j :: 0 <= j < m ==> a[j] == 0
    ensures forall j :: m <= j < a.Length ==> a[j] == old(a[j])
  {
    // ? assert forall j :: 0 <= j < a.Length ==> a[j] == old(a[j]);
    for i := 0 to m
      invariant forall j :: 0 <= j < i ==> a[j] == 0
      invariant forall j :: i <= j < a.Length ==> a[j] == old(a[j])   // ◀ R1
    {
      a[i] := 0;
    }
  }

  // R2 · an index that wraps, `i := (i + 1) % SEATS`, with `invariant i == Seat(s, k)`, changes
  // the CONTEXT: the invariant ties the index i to the number of steps k taken from the start s.
  // Without it the verifier knows nothing about i inside the loop or after it. With a literal
  // modulus the verifier sees that one more step from Seat(s, k) is Seat(s, k + 1), with no help.
  // It also knows that different offsets below SEATS are different seats (so writing the cell at
  // one offset leaves the others alone) and that a full turn comes back to the start (probe).
  method R2_walk(s: int, n: int) returns (i: int)
    requires 0 <= s < SEATS && 0 <= n <= SEATS
    ensures i == Seat(s, n)
  {
    i := s;
    // ? assert Seat(s, SEATS) == s;
    for k := 0 to n
      invariant i == Seat(s, k)   // ◀ R2
    {
      // ? assert 0 <= i < SEATS;
      // ? assert Seat(s, k) == (s + k) % SEATS;
      i := (i + 1) % SEATS;
    }
  }

  // R3 · a ghost out-parameter `ghost c: int` changes the GOAL LIST: the ensures may mention it,
  // so its value must be right at the end, and like any out-parameter it must be assigned on
  // every path (here the first line does that). Code cannot read it, so a loop that needs a
  // counter keeps a compiled one (k) and copies it into c at the end.
  method R3_ghost(n: nat) returns (r: int, ghost c: int)
    ensures c == n && r == 2 * n
  {
    c := 0;
    var k := 0;
    while k < n
      invariant k <= n
    {
      k := k + 1;
    }
    r := 2 * k;
    c := k;   // ◀ R3
  }

  // R4 · `forall j | R(j) ensures P(j) { assert … ; }` changes the CONTEXT: after it,
  // forall j :: R(j) ==> P(j) is known. Here the known fact is about seats Seat(s, e), indexed by
  // offset, and the goal is about every seat j. The verifier never solves for the offset of j:
  // the assert inside names it as a term, so the fact about Seat(s, e) fires at that e. Dafny's %
  // is Euclidean (E020): (j - s) % SEATS is in 0 .. SEATS - 1 even when j < s.
  lemma R4_every(b: seq<int>, s: int)
    requires |b| == SEATS && 0 <= s < SEATS
    requires forall e :: 0 <= e < SEATS ==> b[Seat(s, e)] == 0
    ensures forall j :: 0 <= j < SEATS ==> b[j] == 0
  {
    // ? assert b[Seat(s, 2)] == 0;
    // ? assert b[2] == 0;
    forall j | 0 <= j < SEATS
      ensures b[j] == 0
    {
      assert j == Seat(s, (j - s) % SEATS);   // ◀ R4
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R2 + R3: find the first seat from s, going round, that holds 0. A while loop whose guard
  // reads the array and stops early; the ghost dist says how far it went, copied from the
  // compiled counter k at the end (R3). After the loop the negated guard says: either
  // k == SEATS, or the seat reached holds 0 (the probe).
  method W1_first_zero(a: array<int>, s: int) returns (seat: int, ghost dist: int)
    requires a.Length == SEATS && 0 <= s < SEATS
    ensures 0 <= dist <= SEATS && seat == Seat(s, dist)
    ensures forall e :: 0 <= e < dist ==> a[Seat(s, e)] != 0
    ensures dist < SEATS ==> a[seat] == 0
  {
    var k := 0;
    seat := s;
    while k < SEATS && a[seat] != 0
      invariant 0 <= k <= SEATS && seat == Seat(s, k)            // ◀ W1
      invariant forall e :: 0 <= e < k ==> a[Seat(s, e)] != 0    // ◀ W1
    {
      seat := (seat + 1) % SEATS;
      k := k + 1;
    }
    // ? assert k < SEATS ==> a[seat] == 0;
    dist := k;
  }

  // W2 · R1 + R2 + R4: add 1 at every seat, going once round the table from seat s.
  //   invariants: where the walk is (R2); the offsets done (+1); the offsets not reached keep
  //   their old value (R1; the write at i is at a different offset, R2);
  //   after the loop: the facts are by offset, the ensures by seat, so a forall statement (R4).
  method W2_bump_all(a: array<int>, s: int)
    requires a.Length == SEATS && 0 <= s < SEATS
    modifies a
    ensures forall j :: 0 <= j < SEATS ==> a[j] == old(a[j]) + 1
  {
    var i := s;
    for k := 0 to SEATS
      invariant i == Seat(s, k)                                                       // ◀ W2
      invariant forall e :: 0 <= e < k ==> a[Seat(s, e)] == old(a[Seat(s, e)]) + 1    // ◀ W2
      invariant forall e :: k <= e < SEATS ==> a[Seat(s, e)] == old(a[Seat(s, e)])    // ◀ W2
    {
      a[i] := a[i] + 1;
      i := (i + 1) % SEATS;
    }
    forall j | 0 <= j < SEATS
      ensures a[j] == old(a[j]) + 1
    {
      assert j == Seat(s, (j - s) % SEATS);                                           // ◀ W2
    }
  }
}
