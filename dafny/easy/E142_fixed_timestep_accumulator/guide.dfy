/* Guide for E142 (Fixed-timestep accumulator with a spiral-of-death clamp).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E142_fixed_timestep_accumulator/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny E142` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: the entries combined, on objects that are not the exercise's (a kitchen scale, no time).
Assumed: Dafny basics (methods with one or more out-parameters, `requires`/`ensures`, `if`, `const`).
*/
module E142Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  const CARTON: int := 12   // eggs in a full carton (R1)
  const LOUDEST: int := 10  // the top of a volume dial (R2)
  const KG: int := 1000     // grams in a kilogram (W1)
  const TOP: int := 9       // the largest kilogram digit a kitchen scale can show (W1)

  // ==== Part R ===============================================================================

  // R1 · `x / d` and `x % d` with a constant d > 0 change the CONTEXT: 0 <= x % d < d and
  // x / d * d + x % d == x are known with no step. So / counts the whole groups of d, % is what is
  // left, and together they lose nothing. A `const` with a value (CARTON) counts as that number.
  // Here: pack eggs into full cartons; the rest stay loose.
  method R1_pack(eggs: int) returns (full: int, loose: int)
    requires eggs >= 0
    ensures full >= 0 && 0 <= loose < CARTON
    ensures full * CARTON + loose == eggs
  {
    full, loose := eggs / CARTON, 0;
    // ? assert full * CARTON <= eggs;
    // ? assert full * CARTON == eggs;
    loose := eggs % CARTON;             // ◀ R1
  }

  // The caller sees only the ensures, but they leave one possible answer.
  method R1_caller() {
    var f, l := R1_pack(30);
    // ? assert f == 2 && l == 6;
  }

  // R2 · clamping, `if v > LIMIT { v := LIMIT; }`, changes the CONTEXT: after the `if` the verifier
  // knows what holds on both paths. Either the branch ran and v == LIMIT, or it did not and
  // v <= LIMIT with v unchanged. So v <= LIMIT holds either way, and no assert is needed.
  // Here: a volume dial that stops at LOUDEST.
  method R2_dial(want: int) returns (v: int)
    ensures v <= LOUDEST
    ensures want <= LOUDEST ==> v == want
  {
    v := want;
    // ? assert v <= LOUDEST;
    if v > LOUDEST { v := LOUDEST; }    // ◀ R2
    // ? assert v <= want;
    // ? assert v == want;
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2: a kitchen scale shows a weight of w grams as kilograms and grams, with one digit
  // for the kilograms. Split w (R1); if the kilograms do not fit, show the largest reading,
  // 9 kg 999 g (R2). The reading is exact as long as it fits, and never more than w.
  method W1_scale(w: int) returns (kg: int, g: int)
    requires w >= 0                                       // ◀ W1
    ensures 0 <= kg <= TOP && 0 <= g < KG
    ensures w <= 9999 ==> kg * KG + g == w
    ensures w > 9999 ==> kg == TOP && g == 999
  {
    kg, g := w / KG, w % KG;
    // ? assert kg * KG + g == w;
    if kg > TOP { kg, g := TOP, KG - 1; }                 // ◀ W1
    // ? assert kg * KG + g <= w;
    // ? assert kg * KG + g >= w;
  }
}
