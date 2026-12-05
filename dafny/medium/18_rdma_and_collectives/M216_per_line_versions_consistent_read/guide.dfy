/* Guide for M216 (Consistent one-sided READ with per-line versions).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/18_rdma_and_collectives/M216_per_line_versions_consistent_read/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M216` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a notice board, not memory lines).
Assumed: Dafny basics (lemmas, `requires`/`ensures`, datatypes, update syntax `s.(f := v)`,
`match`, sequences, `exists` and `forall`).
*/
module M216Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A generic state machine G: a source number src that only grows by even amounts (Bump), and a
  // copy that a Copy step takes from src. Same shape as the exercise: a state datatype, an Init
  // predicate, a Step datatype of labels, NextStep, Next as `exists` over labels, and IsTrace.
  datatype GState = GState(src: int, copy: int)
  datatype GStep = Bump(amt: int) | Copy

  ghost predicate GInit(s: GState) { s == GState(0, 0) }

  ghost predicate GNextStep(s: GState, s': GState, st: GStep)
  {
    match st
    case Bump(amt) => amt % 2 == 0 && s' == s.(src := s.src + amt)
    case Copy      => s' == s.(copy := s.src)
  }

  ghost predicate GNext(s: GState, s': GState) { exists st :: GNextStep(s, s', st) }

  ghost predicate GIsTrace(t: seq<GState>)
  {
    |t| >= 1 && GInit(t[0]) && forall k :: 0 <= k < |t| - 1 ==> GNext(t[k], t[k + 1])
  }

  // ==== Part R ===============================================================================

  // R1 · a guard before an index, inside a predicate body, changes the GOAL LIST. Every index in
  // a predicate body must be in range, and the verifier checks that where the index is written,
  // from what is to its LEFT (earlier conjuncts, the left side of `==>`) only. Here a stored
  // number picks[k] names a row: `rows[picks[k]]` needs picks[k] < |rows| first, and
  // `rows[picks[k]][0]` needs that row to be nonempty first.
  ghost predicate R1_Picks(rows: seq<seq<int>>, picks: seq<nat>)
  {
    forall k :: 0 <= k < |picks| ==>
      && picks[k] < |rows|                // ◀ R1
      && |rows[picks[k]]| > 0             // ◀ R1
      && rows[picks[k]][0] > 0
  }

  // R2 · strengthening an invariant changes the GOAL LIST of the step lemma. "copy is even" is
  // true in every reachable state but NOT inductive: a Copy step takes copy from src, and the
  // invariant says nothing about src. Adding the fact about the SOURCE the copy is read from
  // makes it inductive. The step lemma has an empty body: the invariant alone must carry it.
  ghost predicate R2_Inv(s: GState)
  {
    && s.copy % 2 == 0
    && s.src % 2 == 0                     // ◀ R2
  }

  lemma R2_step(s: GState, s': GState)
    requires R2_Inv(s) && GNext(s, s')
    ensures R2_Inv(s')
  {
    // ? assert s'.src % 2 == 0;
  }

  // R3 · `assert NextStep(s, s', label);` changes the CONTEXT. Next(s, s') is `exists st :: …`,
  // and the verifier never invents a witness: it tries only terms already in the proof. Asserting
  // NextStep at the label puts the term in, and Next(s, s') follows. Every step of a hand-written
  // trace needs one, also a step whose label has no parameter (Copy).
  lemma R3_witness() returns (t: seq<GState>)
    ensures GIsTrace(t) && t[|t| - 1].copy == 4
  {
    var s0 := GState(0, 0);
    var s1 := GState(4, 0);
    var s2 := GState(4, 4);
    assert GNextStep(s0, s1, Bump(4));    // ◀ R3
    assert GNextStep(s1, s2, Copy);       // ◀ R3
    // ? assert GNext(s0, s2);
    // ? assert [s1.copy, s2.copy] != [4, 4];
    t := [s0, s1, s2];
  }

  // ==== Part W ===============================================================================

  // A notice board. eds is a ghost, append-only list of every edition's text. posted is the note
  // on the board: Note(ed, text), the edition number and its text. Publish(x) appends x to eds and
  // posts it; Snap photographs the posted note, appending it to photos.
  datatype Note = Note(ed: nat, text: int)
  datatype Board = Board(posted: Note, photos: seq<Note>, eds: seq<int>)
  datatype BStep = Publish(x: int) | Snap

  ghost predicate BInit(b: Board) { b == Board(Note(0, 0), [], [0]) }

  ghost predicate BNextStep(b: Board, b': Board, st: BStep)
  {
    match st
    case Publish(x) => b' == b.(posted := Note(|b.eds|, x), eds := b.eds + [x])
    case Snap       => b' == b.(photos := b.photos + [b.posted])
  }

  ghost predicate BNext(b: Board, b': Board) { exists st :: BNextStep(b, b', st) }

  ghost predicate BIsTrace(t: seq<Board>)
  {
    |t| >= 1 && BInit(t[0]) && forall k :: 0 <= k < |t| - 1 ==> BNext(t[k], t[k + 1])
  }

  // W1 · R1 + R2: every photo shows the text of the edition it names. The photo clause is what
  // we want; Snap keeps it only because the posted note is right too (R2), and each `eds[…]`
  // needs its guard first (R1). The three lemmas have empty bodies: BInv alone carries them.
  ghost predicate BInv(b: Board)
  {
    && (forall k :: 0 <= k < |b.photos| ==>
          b.photos[k].ed < |b.eds| && b.photos[k].text == b.eds[b.photos[k].ed])
    && b.posted.ed < |b.eds|                                  // ◀ W1
    && b.posted.text == b.eds[b.posted.ed]                    // ◀ W1
  }

  lemma W1_init(b: Board)
    requires BInit(b)
    ensures BInv(b)
  {}

  lemma W1_step(b: Board, b': Board)
    requires BInv(b) && BNext(b, b')
    ensures BInv(b')
  {}

  lemma W1_use(b: Board, k: int)
    requires BInv(b) && 0 <= k < |b.photos|
    ensures b.photos[k].text == b.eds[b.photos[k].ed]
  {}

  // W2 · R3 on the board: a run whose two photos disagree. Name each state as a literal, assert
  // BNextStep once per step, return the literal sequence. The last fact needs no step.
  lemma W2_two_photos() returns (t: seq<Board>)
    ensures BIsTrace(t) && |t[|t| - 1].photos| == 2
    ensures t[|t| - 1].photos[0].text != t[|t| - 1].photos[1].text
  {
    var b0 := Board(Note(0, 0), [], [0]);
    var b1 := Board(Note(0, 0), [Note(0, 0)], [0]);
    var b2 := Board(Note(1, 5), [Note(0, 0)], [0, 5]);
    var b3 := Board(Note(1, 5), [Note(0, 0), Note(1, 5)], [0, 5]);
    assert BNextStep(b0, b1, Snap);                            // ◀ W2
    assert BNextStep(b1, b2, Publish(5));                      // ◀ W2
    assert BNextStep(b2, b3, Snap);                            // ◀ W2
    // ? assert BNextStep(b1, b2, Publish(6));
    t := [b0, b1, b2, b3];
  }
}
