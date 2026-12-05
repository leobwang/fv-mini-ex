/* Guide for E132 (One synchronous shared-memory phase).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet). A probe that is an
    `ensures` line asks the same about the function's body.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E132_synchronous_phase_step/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny E132` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Assumed: functions with `ensures` (a body that is one expression); `seq<int>`, sequence literals
`[1, 2]`, length `|s|`, indexing `s[i]`; the seq comprehension `seq(n, i => e)` (E035).
*/
module E132Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Two phases of a block whose shared memory is a seq<int> s, one cell per thread, written as
  // functions from the memory before the phase to the memory after it:
  //   R1_Double:  s[tid] = 2 * s[tid];                          (each thread doubles its cell)
  //   R2_ShiftUp: s[tid] = (tid >= k) ? s[tid - k] : 0;         (copy the cell k below, or 0)

  // ==== Part R ===============================================================================

  // R1 · a seq comprehension with a partial lambda, `seq(n, tid requires 0 <= tid < n => e)`,
  // changes the CONTEXT twice. Inside e, 0 <= tid < n is known, so e may index a sequence of
  // length n at tid. Afterwards the verifier knows the length is n and that element k is e at
  // tid = k, for every 0 <= k < n, so ensures about both need no step (the length ensures comes
  // first: the element ensures indexes R1_Double(s), which is well-formed only once the length
  // is known). Read as a phase: one thread per element, and element tid is what thread tid
  // leaves in its cell.
  function R1_Double(s: seq<int>): seq<int>
    ensures |R1_Double(s)| == |s|
    // ? ensures forall k :: 0 <= k < |s| ==> R1_Double(s)[k] == 2 * s[k]
  {
    seq(|s|, tid
      requires 0 <= tid < |s|                   // ◀ R1
      => 2 * s[tid])
  }

  // R2 · inside a lambda, the enclosing function's `requires` and an if-then-else guard change
  // the CONTEXT: the function's requires is known everywhere in its body, lambdas included, and
  // in `if c then e1 else e2` the guard c is known while e1 is checked. So a CUDA guard
  // `if (tid >= k)` becomes an if-then-else, and that guard, with the requires, is what keeps the
  // index s[tid - k] of the active threads in range. The probe drops the guard.
  function R2_ShiftUp(s: seq<int>, k: int): seq<int>
    requires 0 <= k                             // ◀ R2
  {
    // ? assert |seq(|s|, tid requires 0 <= tid < |s| => s[tid - k])| == |s|;
    seq(|s|, tid requires 0 <= tid < |s| => if tid >= k then s[tid - k] else 0)
  }

  // R3 · a sequence update `p[t := v]` changes the CONTEXT: p[t] == v afterwards and every other
  // element is unchanged. A chain of updates is a run of the threads one after another IN PLACE:
  // each update reads the current p, including cells earlier threads already wrote. A phase
  // written as one seq comprehension over s is the SYNCHRONOUS model instead: every thread reads
  // s, the memory before the phase. The two agree on a race-free phase (R1_Double: each thread
  // touches only its own cell) and can differ on a racy one (R2_ShiftUp(m, 1): thread 1 reads
  // cell 0, which thread 0 writes).
  lemma R3_synchronous() {
    var m := [1, 2, 3, 4];
    var p := m[0 := 0];        // R2_ShiftUp(m, 1) in place: thread 0, then 1, 2, 3
    p := p[1 := p[0]];
    p := p[2 := p[1]];
    p := p[3 := p[2]];
    // ? assert R2_ShiftUp(m, 1) == [0, 1, 2, 3];
    // ? assert p == [0, 0, 0, 0];
    // ? assert p == R2_ShiftUp(m, 1);
    var q := m[0 := 2 * m[0]]; // R1_Double(m) in place: thread 0, then 1, 2, 3
    q := q[1 := 2 * q[1]];
    q := q[2 := 2 * q[2]];
    q := q[3 := 2 * q[3]];
    // ? assert q == R1_Double(m);
  }
}
