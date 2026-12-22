/* Guide for M199 (Tree-PLRU, 4 ways).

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
      `tools/check-file dafny/medium/17_memory_hierarchy/M199_tree_plru_four_way/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny M199` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a desk fan and its remote).
Assumed: Dafny basics (functions, lemmas, `requires`/`ensures`, datatypes, `if` expressions,
subset types).
*/
module M199Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A desk fan: power, a speed and a swing flag. Key is a subset type: the three remote buttons.
  // Press(f, k): button 0 toggles the power; button 1 sets speed 1 without swing; button 2 sets
  // speed 3 with swing. Each branch changes only the fields it names (R1). Noise(f) is how loud
  // the fan is. Seat is a subset type: 6 seats in two rows of 3 (front 0..2, back 3..5); Col(s)
  // is the column seat s sits in.
  datatype Fan = Fan(on: bool, speed: int, swing: bool)
  type Key = k: int | 0 <= k < 3
  type Seat = s: int | 0 <= s < 6

  function Press(f: Fan, k: Key): Fan
  {
    if k == 0 then f.(on := !f.on)
    else if k == 1 then f.(speed := 1, swing := false)
    else f.(speed := 3, swing := true)
  }

  function Noise(f: Fan): int
  {
    if f.on then 10 * f.speed + (if f.swing then 5 else 0) else 0
  }

  function Col(s: Seat): int
  {
    s % 3
  }

  // ==== Part R ===============================================================================

  // R1 · `d.(f := v, g := u)` (datatype update) changes the CONTEXT: the result has f == v and
  // g == u, and every field it does not name equals d's. Several fields go in one update,
  // separated by commas. A constructor call Fan(…, …, …) must give every field instead: it keeps
  // a field only if you repeat d's value there (Fan(true, 2, f.swing)); a constant (false) in
  // that place loses it. R1_update starts g as such a constructor call; the step replaces it.
  lemma R1_update(f: Fan) returns (g: Fan)
    ensures g.on && g.speed == 2 && g.swing == f.swing
  {
    // ? assert f.(on := true, speed := 2).swing == f.swing;
    // ? assert f.(on := true, speed := 2) == Fan(true, 2, f.swing);
    // ? assert f.(on := true) == f;
    g := Fan(true, 2, false);
    g := f.(on := true, speed := 2);                               // ◀ R1
  }

  // R2 · applying a non-recursive function changes the CONTEXT: the verifier knows its body at
  // those arguments, nested calls included. So a lemma whose ensures are facts about calls,
  // concrete or not, needs no proof steps: R2_tests has an empty body. A wrong claim fails at
  // its own ensures line (try the probes).
  lemma R2_tests(f: Fan)
    ensures Press(Press(f, 0), 0) == f
    ensures Press(Press(f, 1), 2) == Press(f, 2)
    ensures Noise(Press(Fan(false, 3, true), 0)) == 35
  {
    // ? assert Press(f, 1) == f;
    // ? assert Press(Press(f, 2), 1) == Press(f, 2);
  }

  // R3 · `assert P(t);` before an `exists x :: P(x)` goal changes the CONTEXT: the verifier never
  // invents a witness; it tries only the terms already in the proof. The assert puts the term
  // P(t) in, and the exists follows. The witness must be right: a wrong one fails the assert.
  lemma R3_loud()
    ensures exists f: Fan :: Noise(f) == 35
  {
    // ? assert Noise(Fan(true, 3, false)) == 35;
    assert Noise(Fan(true, 3, true)) == 35;                       // ◀ R3
  }

  // R4 · a witness built from a parameter: when the ensures says "for this s, there is a t", the
  // witness depends on s. Name it with `var t: Seat := if … then … else …;` (the verifier checks
  // that the value lies in Seat), then assert the property at t, as in R3. The var alone puts in
  // no term the exists can use.
  lemma R4_behind(s: Seat)
    ensures exists t: Seat :: t != s && Col(t) == Col(s)
  {
    // ? assert exists t: Seat :: t != s && Col(t) == Col(s);
    var t: Seat := if s < 3 then s + 3 else s - 3;
    // ? assert t != s;
    assert Col(t) == Col(s);                                       // ◀ R4
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 + R4: from any fan, two presses reach "on, at speed 3". Two binders a and b; the
  // first press depends on f (switch it on only if it is off, otherwise press 2 once more), the
  // second is always 2. One assert at the two witnesses; R2 unfolds both presses.
  lemma W1_reach(f: Fan)
    ensures exists a: Key, b: Key :: Press(Press(f, a), b).on && Press(Press(f, a), b).speed == 3
  {
    var a: Key := if f.on then 2 else 0;
    assert Press(Press(f, a), 2).on && Press(Press(f, a), 2).speed == 3;   // ◀ W1
  }

  // W2 · R2 + R3: a concrete counterexample with several binders. "Two different presses always
  // change the fan" is false: some fan f and keys a != b give Press(Press(f, a), b) == f. All
  // three witnesses are literals, so one assert of the composition supplies them; the
  // inequality a != b is then checked on the literals.
  lemma W2_undo()
    ensures exists f: Fan, a: Key, b: Key :: a != b && Press(Press(f, a), b) == f
  {
    assert Press(Press(Fan(true, 3, true), 1), 2) == Fan(true, 3, true);  // ◀ W2
  }
}
