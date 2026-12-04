/* Guide for M122 (Register renaming and the free list).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/10_computer_architecture/M122_register_renaming_free_list/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny M122` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a double-buffered screen).
Assumed: Dafny basics (datatypes, functions, predicates, lemmas, `requires`/`ensures`, sequences
and sets).
*/
module M122Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Distinct(s): no value occurs twice in s. Written over pairs i < j; the probes in R1 show that
  // the verifier also gets the i != j form from it.
  ghost predicate Distinct(s: seq<nat>) {
    forall i, j :: 0 <= i < j < |s| ==> s[i] != s[j]
  }

  // A phone's speed dial: button k calls contact dial[k], and book[c] is contact c's number.
  // Shown(dial, book) is what the buttons show: button k shows book[dial[k]]. Fits says every
  // button names a contact that exists, so Shown may index book.
  ghost predicate Fits(dial: seq<nat>, book: seq<int>) {
    forall k :: 0 <= k < |dial| ==> dial[k] < |book|
  }

  ghost function Shown(dial: seq<nat>, book: seq<int>): seq<int>
    requires Fits(dial, book)
  {
    seq(|dial|, k requires 0 <= k < |dial| => book[dial[k]])
  }

  // ==== Part R ===============================================================================

  // R1 · `s[k := v]` keeps Distinct when v is not already in s: `requires v !in s` changes the
  // CONTEXT. Every other entry keeps its value, and none of them equals v. Without the requires,
  // v may equal some s[i] with i != k, and the update makes a duplicate.
  lemma R1_put(s: seq<nat>, k: nat, v: nat)
    requires Distinct(s) && k < |s|
    requires v !in s                         // ◀ R1
    ensures Distinct(s[k := v])
  {
    // ? assert forall i, j :: 0 <= i < |s| && 0 <= j < |s| && i != j ==> s[i] != s[j];
    // ? assert forall i :: 0 <= i < |s| && i != k ==> s[i] != s[k];
  }

  // R2 · set cardinality: `|A + {y}| == |A| + 1` needs `requires y !in A`, which changes the
  // CONTEXT. Adding an element that is already there changes nothing, so the size stays. The
  // probes show the size facts the verifier knows with no step (removing a member, a literal, a
  // nonempty set has a member) and one it does not (a subset is no larger).
  lemma R2_add(A: set<nat>, B: set<nat>, x: nat, y: nat)
    requires y !in A                         // ◀ R2
    ensures |A + {y}| == |A| + 1
  {
    // ? assert x in A ==> |A - {x}| == |A| - 1;
    // ? assert |{5, 6, 7}| == 3;
    // ? assert |A| == 3 ==> exists z :: z in A;
    // ? assert B <= A ==> |B| <= |A|;
  }

  // R3 · a view through an index table, Shown(dial, book), and `requires c !in dial`, which
  // changes the CONTEXT: overwriting book[c] for a contact no button names leaves every button's
  // value, and so the whole view, unchanged. Sequences are compared element by element with no
  // step. The probe points button k at c after writing c: the view changes at k only.
  lemma R3_unused(dial: seq<nat>, book: seq<int>, c: nat, v: int, k: nat)
    requires Fits(dial, book) && c < |book| && k < |dial|
    requires c !in dial                      // ◀ R3
    ensures Shown(dial, book[c := v]) == Shown(dial, book)
  {
    // ? assert Shown(dial[k := c], book[c := v]) == Shown(dial, book)[k := v];
  }

  // R4 · an invariant lemma with an empty body, `requires Ok(t) ensures Ok(Step(t))`, changes the
  // GOAL LIST: the verifier unfolds Ok and Step, and a failure carries two related locations, the
  // `ensures` and "this proposition could not be proved" at the conjunct of Ok that the step
  // breaks. A parking lot: spot k holds car cars[k], and permits is the set of cars allowed in.
  // Ok's first conjunct: every parked car has a permit. Replace(t, k, c) sends the car in spot k
  // away, cancels its permit, and parks car c (with a new permit) in spot k. If a SECOND spot
  // holds the same car number, that car loses its permit, and the first conjunct breaks: true of
  // the lot, but not kept by the step. The supporting conjunct rules that state out. Ok is written
  // one conjunct per line, so a line can be commented out.
  datatype Lot = Lot(cars: seq<nat>, permits: set<nat>)

  ghost predicate R4_Ok(t: Lot) {
    && (forall k :: 0 <= k < |t.cars| ==> t.cars[k] in t.permits)
    && Distinct(t.cars)                      // ◀ R4
  }

  function Replace(t: Lot, k: nat, c: nat): Lot
    requires k < |t.cars|
  {
    Lot(t.cars[k := c], (t.permits - {t.cars[k]}) + {c})
  }

  lemma R4_replace(t: Lot, k: nat, c: nat)
    requires R4_Ok(t) && k < |t.cars| && c !in t.cars
    ensures R4_Ok(Replace(t, k, c))
  {}

  // ==== Part W ===============================================================================

  // W1 · R3 + R4: a double-buffered screen. The display shows buffer `front`; the program draws
  // into buffer `back`, then Flip swaps the two names, so the viewer never sees a half-drawn
  // frame. Seen(s) is what the viewer sees. Ok is the guide's invariant: its first conjunct is
  // only the sizes and bounds, and Draw's precondition. The second is the design: drawing goes to
  // a buffer the display does not show (R3), and Flip keeps that (R4). Without it W1_draw fails on
  // its view ensures: Draw may overwrite the buffer on screen.
  datatype Screen = Screen(front: nat, back: nat, buf: seq<int>)

  ghost predicate W1_Ok(s: Screen) {
    && |s.buf| == 2 && s.front < 2 && s.back < 2
    && s.front != s.back                     // ◀ W1
  }

  function Draw(s: Screen, v: int): Screen
    requires |s.buf| == 2 && s.back < 2
  {
    s.(buf := s.buf[s.back := v])
  }

  function Flip(s: Screen): Screen {
    Screen(s.back, s.front, s.buf)
  }

  ghost function Seen(s: Screen): int
    requires |s.buf| == 2 && s.front < 2
  {
    s.buf[s.front]
  }

  lemma W1_draw(s: Screen, v: int)
    requires W1_Ok(s)
    ensures W1_Ok(Draw(s, v))
    ensures Seen(Draw(s, v)) == Seen(s)
  {}

  lemma W1_flip(s: Screen)
    requires W1_Ok(s)
    ensures W1_Ok(Flip(s))
    ensures Seen(Flip(s)) == s.buf[s.back]
  {}
}
