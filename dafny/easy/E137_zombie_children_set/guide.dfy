/* Guide for E137 (Zombie children of a process).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet). A probe that is a
    `var` line asks whether that expression is accepted at all.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E137_zombie_children_set/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny E137` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: the entries combined, on objects that are not the exercise's (a pile of exam papers).
Assumed: Dafny basics (functions, `requires`/`ensures`, sequences, datatypes, `set<T>` and `in`).
*/
module E137Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A pile of exam papers, s: seq<Paper>; the index k is the paper's place in the pile. A paper
  // is Blank, or Marked(student, grade): handed in by that student and marked. A grade is Pass,
  // or Fail(points) with the points the paper scored.
  datatype Grade = Pass | Fail(points: int)
  datatype Paper = Blank | Marked(student: int, grade: Grade)

  // ==== Part R ===============================================================================

  // R1 · a set comprehension over indices, `set k | 0 <= k < |s| && P(k)`, changes the CONTEXT:
  // y is a member exactly when 0 <= y < |s| and P(y) hold, so a membership `ensures` that says
  // the same needs no step. The range comes first: it bounds k (an unbounded k is rejected
  // before verification) and it guards the index s[k] in the tests after it. Here: the places
  // of the positive numbers in s. The size of the set is not known.
  ghost function R1_Positive(s: seq<int>): (r: set<int>)
    ensures forall k :: k in r <==> (0 <= k < |s| && s[k] > 0)
  {
    set k | 0 <= k < |s|
      && s[k] > 0                              // ◀ R1
  }

  lemma R1_use(s: seq<int>) {
    // ? assert 0 in R1_Positive([5, -1]);
    // ? assert 1 !in R1_Positive([5, -1]);
    // ? assert |R1_Positive(s)| <= |s|;
    // ? var bad := set k | s[k] > 0;
    // ? var bad := set k | s[k] > 0 && 0 <= k < |s|;
  }

  // R2 · a discriminator `d.C?` before a destructor `d.f` changes the GOAL: reading the field
  // f of d (d.student, d.grade) adds the goal d.C? for the constructor C that has f, and
  // `d.C? && …` (or `if d.C? then … else …`) supplies it to everything to its right. A
  // discriminator of a field, d.grade.Fail?, reads d.grade first, so it needs d.Marked? too. A
  // discriminator alone adds no goal, and it is the way to ask "built by C?" of a constructor
  // with fields (Fail alone is not a value). Every value is built by exactly one constructor, so
  // ruling one out decides the other.
  lemma R2_use(x: Paper) {
    // ? var n := x.student;
    // ? var n := if x.Marked? then x.student else -1;
    // ? var b := x.grade.Fail?;
    // ? var b := x.Marked? && x.grade.Fail?;
    // ? var b := x.Marked? && x.grade == Fail;
    // ? var b := x.student == 3 && x.Marked?;
    // ? assert !x.Blank? ==> x.Marked?;
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2: the places of the borderline papers, the failed ones that scored at least 45
  // points (a second marker reads them). One comprehension over the places k (R1); the tests
  // on s[k] in guard order: Marked? before .grade, Fail? before .points (R2). The test lemma
  // checks it on one pile.
  ghost function W1_Borderline(s: seq<Paper>): set<int> {
    set k | 0 <= k < |s| && s[k].Marked? && s[k].grade.Fail?
      && s[k].grade.points >= 45               // ◀ W1
  }

  lemma W1_test()
    ensures W1_Borderline([Marked(7, Fail(40)), Marked(8, Fail(47)), Blank, Marked(9, Pass)]) == {1}
  {
    // ? assert 0 !in W1_Borderline([Marked(7, Fail(40)), Marked(8, Fail(47)), Blank, Marked(9, Pass)]);
  }
}
