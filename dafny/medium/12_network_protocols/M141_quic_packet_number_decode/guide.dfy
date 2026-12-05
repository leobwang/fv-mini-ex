/* Guide for M141 (QUIC packet-number decoding).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/12_network_protocols/M141_quic_packet_number_decode/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny M141` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: the entries combined on rounding to tens (no packet numbers, no low bytes).
Assumed: Dafny basics (methods with `requires`/`ensures`, `if`/`else`, `const`, functions,
`assert`, `forall` in specs).
*/
module M141Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // K = 10: the guide rounds to multiples of ten. M = 100: the range [0, M) is the guide's
  // "valid numbers". Gap(a, b) is the distance between a and b on the number line.
  const K: int := 10
  const M: int := 100
  function Gap(a: int, b: int): int { if a < b then b - a else a - b }

  // ==== Part R ===============================================================================

  // R1 · `x % K` with a literal (or `const`) K changes nothing by itself: the CONTEXT already
  // knows the facts below, with no step. Dafny's `%` is never negative, even for negative x
  // (-3 % 10 is 7), so x - x % K is the multiple of K at or below x: x with its last digit
  // cleared. Adding d < K puts d in that digit. With a variable modulus m the same facts are
  // nonlinear arithmetic, and the verifier often cannot prove them. (No step: every probe is
  // either known or unknown.)
  lemma R1_mod(x: int, d: int)
    requires 0 <= d < K
  {
    // ? assert 0 <= x % K < K;
    // ? assert (x - x % K) % K == 0;
    // ? assert x - K < x - x % K <= x;
    // ? assert (x - x % K + d) % K == d;
    // ? assert (x + K) % K == x % K;
    // ? assert (-3) % K == 7;
  }
  lemma R1_variable_modulus(x: int, m: int)
    requires m > 0
  {
    // ? assert 0 <= x % m < m;
    // ? assert (x - x % m) % m == 0;
  }

  // R2 · a closest-point postcondition `forall q :: Ok(q) ==> Gap(r, x) <= Gap(q, x)` changes
  // the GOAL LIST (Ok(q): q is an allowed answer, here q % K == 0): one goal that covers every q
  // at once, checked on every path through the body.
  // With a literal K the verifier proves it by itself. So the work is the code: a path that
  // returns a farther point fails this postcondition. The `<=` means ties are allowed: when two
  // points are equally close, either one is a right answer.
  method R2_round(x: int) returns (r: int)
    ensures r % K == 0
    ensures forall q :: q % K == 0 ==> Gap(r, x) <= Gap(q, x)
  {
    r := x - x % K;
    if x % K > K / 2 { r := r + K; }   // ◀ R2
    // ? assert Gap(r, x) <= K / 2;
    // ? assert x % K == 5 ==> Gap(r + K, x) == Gap(r, x);
  }

  // R3 · a range in the postcondition (`0 <= r < M`, and only in-range q in the forall) changes
  // the GOAL LIST: the range is one more goal. Near an edge the nearest point can fall outside
  // the range; then the closest point inside it is the one on the other side, and the code must
  // say so. The range postcondition is the one that fails when it does not.
  method R3_round_in(x: int) returns (r: int)
    requires 0 <= x < M
    ensures 0 <= r < M && r % K == 0
    ensures forall q :: 0 <= q < M && q % K == 0 ==> Gap(r, x) <= Gap(q, x)
  {
    r := x - x % K;
    if x % K > K / 2 { r := r + K; }
    // ? assert r < M;
    if r >= M { r := r - K; }   // ◀ R3
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 + R3: the multiple of ten in [0, M) closest to ANY x, below or above the range.
  // Round with R1 and R2, then bring the result back inside, one edge at a time (R3 twice).
  method W1_round_any(x: int) returns (r: int)
    ensures 0 <= r < M && r % K == 0
    ensures forall q :: 0 <= q < M && q % K == 0 ==> Gap(r, x) <= Gap(q, x)
  {
    r := x - x % K;
    if x % K > K / 2 { r := r + K; }
    if r >= M { r := M - K; }   // ◀ W1
    if r < 0 { r := 0; }        // ◀ W1
  }
}
