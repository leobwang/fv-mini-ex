/* Guide for M238 (Cyclic PID allocation).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet). A probe that is not an
    `assert` is a broken alternative, there to show its error.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/20_processes_and_scheduling/M238_cyclic_pid_allocation/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny M238` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (seats, not PIDs).
Assumed: Dafny basics (methods, `requires`/`ensures`, `for` loops with invariants, arrays,
sequences and slices `a[..]`, `modifies` and `old`, ghost functions).
*/
module M238Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A restaurant's seats are numbered 0, ..., n-1, and taken: array<bool> says which are
  // occupied (taken[s] for seat s). R1 and R2 treat them as one straight row; R3 and W1 put them
  // around a round table, where seat n-1 is next to seat 0.
  // FromBack(s, n): how many seats an usher walking the row from the back (seat n-1 first)
  // passes before reaching seat s.
  // Clockwise(from, s, n): how many seats a host walking clockwise around the table from seat
  // `from` passes before reaching seat s: from + 1, ..., n-1 come first (0, 1, ...), then
  // 0, ..., from (from comes last).
  ghost function FromBack(s: int, n: int): int
  {
    n - 1 - s
  }

  ghost function Clockwise(from: int, s: int, n: int): int
  {
    if s > from then s - from - 1 else s + n - from - 1
  }

  // ==== Part R ===============================================================================

  // R1 · a `return` inside a loop, and an invariant indexed by scan position, change the GOAL
  // LIST. At a `return` every `ensures` is a goal, proved from the invariant, the loop bounds and
  // the `if` test; the invariant is not checked on that pass. The code after the loop runs only
  // when the loop ran to the end, so it knows the invariant at the last value. When the
  // postconditions speak of a scan order through a position function (FromBack here), the
  // invariant says the same thing: every seat at a position below k is taken. One pass keeps it,
  // because exactly one seat has position k: the one the pass looks at.
  method R1_back_free(taken: array<bool>) returns (s: int)
    ensures s == -1 ==> forall j :: 0 <= j < taken.Length ==> taken[j]
    ensures s != -1 ==> 0 <= s < taken.Length && !taken[s]
    ensures s != -1 ==> forall j :: 0 <= j < taken.Length && FromBack(j, taken.Length) < FromBack(s, taken.Length) ==> taken[j]
  {
    var n := taken.Length;
    for k := 0 to n
      invariant forall j :: 0 <= j < n && FromBack(j, n) < k ==> taken[j]   // ◀ R1
    {
      var seat := n - 1 - k;
      // ? assert FromBack(seat, n) == k;
      if !taken[seat] {
        return seat;
      }
    }
    // ? assert forall j :: 0 <= j < n ==> taken[j];
    return -1;
  }

  // R2 · a write just before a `return` inside a loop changes the CONTEXT. The verifier forgets
  // an array's cells at the loop head only for writes on the way back to the loop head. A write
  // followed by `return` never goes back there, so at the loop head the array is still the old
  // one (the first probe), with no "unchanged" invariant, and at the return it is the old array
  // with one cell changed. A write that the loop goes on after, even one that stores the value
  // already there, makes the loop head forget every cell (the second probe, a broken alternative).
  method R2_leave(taken: array<bool>) returns (s: int)
    modifies taken
    ensures s == -1 ==> taken[..] == old(taken[..])
    ensures s != -1 ==> 0 <= s < taken.Length && old(taken[s]) && taken[..] == old(taken[..])[s := false]
  {
    for i := 0 to taken.Length
    {
      // ? assert taken[..] == old(taken[..]);
      // ? taken[i] := taken[i];
      if taken[i] {
        taken[i] := false;                          // ◀ R2
        return i;
      }
    }
    return -1;
  }

  // R3 · a wraparound index written as a case split changes the CONTEXT. After
  // `s := from + 1 + k; if s >= n { s := s - n; }` the verifier knows s on each path, and it
  // splits Clockwise's own if-then-else the same way, so 0 <= s < n and Clockwise(from, s, n) == k
  // need no lemma. The if-then-else expression and the `%` form say the same (the two `assert`
  // probes). Starting one seat too early is the broken alternative (the last probe).
  method R3_seat(from: int, k: int, n: int) returns (s: int)
    requires 0 <= from < n && 0 <= k < n
    ensures 0 <= s < n && Clockwise(from, s, n) == k
  {
    s := from + 1 + k;
    if s >= n { s := s - n; }                       // ◀ R3
    // ? assert s == (if from + 1 + k < n then from + 1 + k else from + 1 + k - n);
    // ? assert s == (from + 1 + k) % n;
    // ? s := if from + k < n then from + k else from + k - n;
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R3, with no early exit: the free seat that comes LAST when the host walks clockwise
  // from seat `from` (-1 if every seat is taken). The loop visits every position k, computes the
  // seat there (R3) and carries the best answer so far in `best` instead of returning. So its
  // invariants are about `best`: while best is -1, every seat already passed is taken (R1's
  // invariant); once best is set, it is a free seat already passed, and every seat passed after
  // it is taken.
  method W1_last_free(taken: array<bool>, from: int) returns (best: int)
    requires 0 <= from < taken.Length
    ensures best == -1 ==> forall j :: 0 <= j < taken.Length ==> taken[j]
    ensures best != -1 ==> 0 <= best < taken.Length && !taken[best]
    ensures best != -1 ==> forall j :: 0 <= j < taken.Length && Clockwise(from, j, taken.Length) > Clockwise(from, best, taken.Length) ==> taken[j]
  {
    var n := taken.Length;
    best := -1;
    for k := 0 to n
      invariant best == -1 ==> forall j :: 0 <= j < n && Clockwise(from, j, n) < k ==> taken[j]                            // ◀ W1
      invariant best != -1 ==> 0 <= best < n && !taken[best] && Clockwise(from, best, n) < k                               // ◀ W1
      invariant best != -1 ==> forall j :: 0 <= j < n && Clockwise(from, best, n) < Clockwise(from, j, n) < k ==> taken[j]   // ◀ W1
    {
      var seat := if from + 1 + k < n then from + 1 + k else from + 1 + k - n;
      // ? assert Clockwise(from, seat, n) == k;
      if !taken[seat] {
        best := seat;
      }
    }
  }
}
