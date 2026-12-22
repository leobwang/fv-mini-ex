/* Guide for M202 (Look-aside cache with leases).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see. A step can be one line of a predicate: commenting it out
    removes that clause.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet). A probe can also be
    one line of a predicate: uncommenting it adds that clause.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/17_memory_hierarchy/M202_lease_guarded_fill/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M202` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (ticket desks, a climb).
Assumed: Dafny basics (functions, lemmas, `requires`/`ensures`, datatypes, maps, sets and
sequences, ghost predicates), and M197's simulation relation (a predicate whose frozen lemmas have
empty bodies; a line there only so that a step keeps another line).
*/
module M202Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Tag(desk, num): a numbered ticket handed out by a desk.
  datatype Tag = Tag(desk: int, num: int)

  // A notice board: its text and its edition number. A Copy is a photocopy taken earlier, with
  // the text and the edition it was taken from. Reposting the board bumps the edition.
  datatype Board = Board(text: int, ed: int)
  datatype Copy = Copy(text: int, ed: int)

  // ==== Part R ===============================================================================

  // R1 · a forall over a set, `forall t :: t in bag ==> P(t)`, changes the CONTEXT with no step
  // when the set changes: after bag + {u} the members are the old ones and u, so the fact needs
  // P(u) and nothing more; after bag - {u} every member is an old one, so it holds for free.
  // A set says nothing about duplicates or order: u !in bag is not known unless something says so.
  lemma R1_set(bag: set<Tag>, u: Tag, top: int)
    requires forall t :: t in bag ==> t.num < top                    // ◀ R1
    requires u.num < top
    ensures forall t :: t in bag + {u} ==> t.num < top
    ensures forall t :: t in bag - {u} ==> t.num < top
  {
    // ? assert u in bag + {u};
    // ? assert forall t :: t in bag - {u} ==> t in bag && t != u;
    // ? assert u !in bag;
  }

  // R2 · an implication line `A ==> B` in a predicate changes the CONTEXT where the predicate is
  // known: B is known only once A is. A step that makes A false keeps the line for free; a step
  // that makes A true must bring B along. The unguarded line (the probe) claims too much: a
  // repost changes the text, and an old copy keeps its text.
  ghost predicate CopyOk(b: Board, p: Copy)
  {
    && (p.ed == b.ed ==> p.text == b.text)                           // ◀ R2
    && p.ed <= b.ed                                                  // ◀ R3
    // ? && p.text == b.text
  }

  lemma R2_use(b: Board, p: Copy)
    requires CopyOk(b, p) && p.ed == b.ed
    ensures p.text == b.text
  {
  }

  // R3 · a bound line `p.ed <= b.ed` (in CopyOk above) changes the CONTEXT of the step lemma:
  // after a repost the edition is b.ed + 1, and the bound tells the verifier that the old copy's
  // edition is not that one, so R2's guard is false and its line holds for free. Without the
  // bound, the error points at R2's line (the one that breaks), not at the missing bound.
  lemma R3_repost(b: Board, p: Copy, x: int)
    requires CopyOk(b, p)
    ensures CopyOk(Board(x, b.ed + 1), p)
  {
    // ? assert p.ed != b.ed + 1;
  }

  // R4 · a witness changes the CONTEXT for an `exists` goal. The verifier never invents a value
  // for `exists j :: P(j)`: it tries only terms already in the proof. Asserting P at a concrete
  // term puts that term in, and the exists follows. Naming a value with `var j := k + 1;` is not
  // enough: the term P(j) itself must appear. The probe asks for the exists before the witness.
  ghost function Twice(x: int): int { 2 * x }

  lemma R4_witness(k: int)
    ensures exists j :: Twice(j) == 2 * k + 2
  {
    // ? assert exists j :: Twice(j) == 2 * k + 2;
    assert Twice(k + 1) == 2 * k + 2;                                // ◀ R4
  }

  // R5 · a stepping-stone assert changes the CONTEXT for a recursive predicate on a short
  // sequence whose elements are not literals. From a goal Climbs(x, hs) the verifier unfolds the
  // definition about two levels by itself; a run of three needs one assert on a suffix (here
  // hs[1..], from the point after the first step). The slice `hs[1..]` of a written sequence is
  // known with no step (the probe).
  function Up(x: int, h: int): int { x + h }

  ghost predicate Climbs(x: int, hs: seq<int>)
    decreases |hs|
  {
    hs == [] || (hs[0] > 0 && Climbs(Up(x, hs[0]), hs[1..]))
  }

  ghost function EndAt(x: int, hs: seq<int>): int
    requires Climbs(x, hs)
    decreases |hs|
  {
    if hs == [] then x else EndAt(Up(x, hs[0]), hs[1..])
  }

  lemma R5_climb(x: int, k: int)
    requires k > 0
    ensures Climbs(x, [k, k, k])
  {
    var hs := [k, k, k];
    // ? assert hs[1..] == [k, k];
    assert Climbs(Up(x, k), hs[1..]);                                // ◀ R5
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R3: ticket desks. next[d] is the number desk d hands out next; every ticket out is
  // below its desk's counter (a bound line, like R3). Take(d) hands out Tag(d, next[d]) and bumps
  // the counter. The bound is what makes the new ticket differ from every ticket already out
  // (the probe); R1 gives the rest with no step. The map update next[d := …] changes one key
  // and keeps the others, with no step.
  ghost predicate Below(bag: set<Tag>, next: map<int, int>)
  {
    forall t :: t in bag ==> t.desk in next && t.num < next[t.desk]
  }

  lemma W1_take(bag: set<Tag>, next: map<int, int>, d: int)
    requires d in next
    requires Below(bag, next)                                        // ◀ W1
    ensures Below(bag + {Tag(d, next[d])}, next[d := next[d] + 1])
  {
    // ? assert forall t :: t in bag ==> t != Tag(d, next[d]);
  }

  // W2 · R4 + R5: some climb from x ends at x + 3 * k. The witness is a written sequence hs; the
  // exists needs the whole claim at it (R4, the last step). Name the points after each step
  // (y1, y2), then work from the end of the run back to its start: a stepping stone for Climbs on
  // the suffix after the first step, one for EndAt on the suffix after the second (EndAt needs
  // its stone one step further on), then the whole claim. EndAt requires Climbs, so Climbs must
  // be known on a suffix before EndAt is asserted there.
  lemma W2_reach(x: int, k: int)
    requires k > 0
    ensures exists hs :: Climbs(x, hs) && EndAt(x, hs) == x + 3 * k
  {
    var hs := [k, k, k];
    var y1 := Up(x, k);
    var y2 := Up(y1, k);
    assert Climbs(y1, hs[1..]);                                      // ◀ W2
    assert EndAt(y2, hs[2..]) == x + 3 * k;                          // ◀ W2
    // ? assert EndAt(y1, hs[1..]) == x + 3 * k;
    assert Climbs(x, hs) && EndAt(x, hs) == x + 3 * k;               // ◀ W2
  }
}
