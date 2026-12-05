/* Guide for M230 (Triton grouped tile ordering covers a ragged output once).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/19_gpu_kernels/M230_grouped_tile_order_ragged/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny M230` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: the entries combined on the hotel (no tiles, no programs, no groups).
Assumed: Dafny basics (methods with `returns`, `requires`/`ensures`, lemmas, `/` and `%`).
*/
module M230Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A hotel whose floors all have w rooms (w > 0). Key k opens door Door(k, w) on floor
  // Floor(k, w), where Floor(k, w) = k / w and Door(k, w) = k % w. The divisor w is not a
  // constant, so both are opaque, as the exercise's PidM and PidN are. Opens(k, f, d, w) says key
  // k opens door d on floor f. Unpack is the guide's own copy of "division with remainder is
  // unique" (AtLeastOnce is a step of its proof), and SameRoom says that two keys opening the
  // same door are the same key. Both are proved here; the entries only call them.
  opaque function Floor(k: int, w: int): int
    requires w > 0
  {
    k / w
  }

  opaque function Door(k: int, w: int): int
    requires w > 0
  {
    k % w
  }

  ghost predicate Opens(k: int, f: int, d: int, w: int)
    requires w > 0
  {
    Floor(k, w) == f && Door(k, w) == d
  }

  lemma AtLeastOnce(a: int, w: int)
    requires a >= 1 && w > 0
    ensures a * w >= w
  {
  }

  lemma Unpack(k: int, w: int, a: int, b: int)
    requires 0 < w && 0 <= b < w && k == a * w + b
    ensures k / w == a && k % w == b
  {
    var a0, b0 := k / w, k % w;
    assert (a - a0) * w == b0 - b;
    if a > a0 { AtLeastOnce(a - a0, w); } else if a < a0 { AtLeastOnce(a0 - a, w); }
  }

  lemma SameRoom(k1: int, k2: int, w: int)
    requires w > 0 && Floor(k1, w) == Floor(k2, w) && Door(k1, w) == Door(k2, w)
    ensures k1 == k2
  {
    reveal Floor(), Door();
  }

  // Lockers (R3): a wall TALL = 6 lockers high, filled in bands of BAND = 4 levels. Band z has
  // Height(z) = min(TALL - z * BAND, BAND) levels: 4, then 2, because 6 is not a multiple of 4.
  // Inside a band the lockers are numbered down each column: locker j of band z is at level
  // z * BAND + j % Height(z) and in column j / Height(z).
  const TALL: int := 6
  const BAND: int := 4

  function Height(z: int): int { if TALL - z * BAND < BAND then TALL - z * BAND else BAND }

  // ==== Part R ===============================================================================

  // R1 · `reveal Floor();` changes the CONTEXT. An opaque function is a black box: the verifier
  // knows its signature and nothing about its body, not even on literals. After the reveal the
  // body is known on every path below it, so the verifier computes Floor on numbers. Each opaque
  // function has its own reveal: revealing Floor tells it nothing about Door.
  lemma R1_reveal()
    ensures Floor(19, 8) == 2
  {
    // ? assert Floor(19, 8) == 2;
    reveal Floor();                    // ◀ R1
    // ? assert Floor(27, 8) == 3;
    // ? assert Door(19, 8) == 3;
  }

  // R2 · `Unpack(k, w, a, b);` (a round-trip lemma call) changes the CONTEXT: it adds
  // k / w == a and k % w == b. Writing k := a * w + b inverts (k / w, k % w), but with a divisor
  // w that is not a constant the verifier cannot see that the division gives back a and b: it
  // searches until it runs out of resource. The call hands it the two facts. Its `requires` are
  // goals at the call: the divisor is positive, and the remainder b is below it.
  method R2_key(f: int, d: int, w: int) returns (k: int)
    requires 0 < w && 0 <= d < w
    ensures Floor(k, w) == f && Door(k, w) == d
  {
    k := f * w + d;
    reveal Floor(), Door();
    // ? assert k / w == f;
    Unpack(k, w, f, d);                // ◀ R2
    // ? assert k % w == d;
  }

  // R3 · a divisor picked by a min (`Height(z)`) changes the GOAL of the call: Unpack's
  // `0 <= b < w` must hold with w the band's own height. In a full band the level inside the
  // band is below BAND; in the short last band it is below Height(z) = 2 only because the wall
  // ends at TALL. So the bound lv < TALL is what the call needs, not lv - z * BAND < BAND.
  method R3_locker(z: int, lv: int, col: int) returns (j: int)
    requires 0 <= col && lv / BAND == z
    requires lv < TALL                 // ◀ R3
    ensures j % Height(z) == lv - z * BAND && j / Height(z) == col
  {
    // ? assert Height(1) == 2;
    // ? assert 0 <= lv - z * BAND < BAND;
    j := col * Height(z) + (lv - z * BAND);
    Unpack(j, Height(z), col, lv - z * BAND);
  }

  // R4 · `forall k1, k2 | P(k1, k2) ensures Q(k1, k2) { L(k1, k2); }` changes the CONTEXT. A
  // lemma call gives its fact for ONE pair of arguments. The forall statement proves Q for an
  // arbitrary pair (the body runs once, on fresh k1 and k2), and afterwards
  // `forall k1, k2 :: P(k1, k2) ==> Q(k1, k2)` is known, for pairs no single call could name.
  lemma R4_lift(w: int)
    requires w > 0
    ensures forall k1, k2 :: Floor(k1, w) == Floor(k2, w) && Door(k1, w) == Door(k2, w) ==> k1 == k2
  {
    forall k1, k2 | Floor(k1, w) == Floor(k2, w) && Door(k1, w) == Door(k2, w) ensures k1 == k2 { SameRoom(k1, k2, w); }   // ◀ R4
  }

  // ==== Part W ===============================================================================

  // W1 · a method call + R4: the key for door d on floor f, and no other key opens that door.
  //   the call k := R2_key(f, d, w): afterwards the verifier knows R2_key's ensures about k,
  //     and nothing from its body (the first probe is known, the second is not);
  //   the first postcondition follows from those ensures;
  //   the second needs every other key k2: a forall statement over k2 calls SameRoom (R4).
  method W1_only_key(f: int, d: int, w: int) returns (k: int)
    requires 0 < w && 0 <= d < w
    ensures Opens(k, f, d, w)
    ensures forall k2 :: Opens(k2, f, d, w) ==> k2 == k
  {
    k := R2_key(f, d, w);
    // ? assert Floor(k, w) == f;
    // ? assert k == f * w + d;
    forall k2 | Opens(k2, f, d, w) ensures k2 == k { SameRoom(k2, k, w); }   // ◀ W1
  }
}
