/* Guide for E062 (Deposit with a ghost history).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E062_ghost_datatype_field/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny E062` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a score log, not an account).
Assumed: Dafny basics (methods, `requires`/`ensures`, sequences, datatypes and the update
`d.(f := e)`), and ghost vs compiled code (E046).
Not shown as probes: compiled code that READS a ghost field is a RESOLUTION error, and a resolution
error stops Dafny from verifying anything in the file. Those lines are quoted in the comments below
(and in cheatsheet.md, with the exact message); paste one in to see it, then remove it.
*/
module E062Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A Score: the current total, a compiled count of the points added so far, and a ghost log of
  // every amount added, oldest first. The log exists only for the verifier.
  datatype Score = Score(total: int, count: nat, ghost log: seq<int>)

  // ==== Part R ===============================================================================

  // R1 · a ghost constructor field `ghost f: T`. The field exists only for the verifier: the
  // compiler erases it. Specifications (`ensures`, `assert`, `ghost var`) read it like any field.
  // Compiled code may still WRITE it, in a constructor call or an update `d.(f := e)`: the new
  // value e is a ghost expression, so it may read ghost fields. An update that leaves f out keeps
  // f's old value, and the GOAL LIST still has every `ensures` about f. (`var len := |r.log|;`
  // is accepted too: Dafny infers that len is ghost, and compiled code may not read len.)
  method R1_ghost_update(s: Score, x: int) returns (r: Score)
    ensures r.total == s.total + x
    ensures r.log == s.log + [x]
  {
    r := s.(total := s.total + x);
    // ? assert r.log == s.log;
    // ? ghost var len := |r.log|;
    r := r.(log := r.log + [x]);     // ◀ R1
    // ? assert r.log == s.log + [x];
  }

  // R2 · a compiled shadow of a ghost field. Compiled code may not read a ghost field:
  // `n := |s.log|;` is the resolution error "a ghost field is allowed only in specification
  // contexts"; `if |s.log| > 0 { n := 1; }` is one too (a compiled assignment in a ghost
  // context). To use the value at run time, keep a compiled field (here `count`) and tie it to the
  // ghost one with a `requires` (CONTEXT) and an `ensures` (GOAL LIST): `s.count == |s.log|`. Then
  // read the compiled field.
  method R2_shadow(s: Score) returns (n: nat)
    requires s.count == |s.log|
    ensures n == |s.log|
  {
    n := 0;
    // ? assert n == |s.log|;
    n := s.count;                    // ◀ R2
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2: drop the last log entry. One update changes the compiled count and the ghost
  // log together (R1), and keeps the shadow `count == |log|` true for the next caller (R2). The
  // `requires` makes `s.count - 1` a nat and the log nonempty. `total` is left alone: subtracting
  // the last amount, `total := s.total - s.log[|s.log| - 1]`, reads the ghost log in compiled
  // code (resolution error); it would need a compiled copy of that amount.
  method W1_drop_last(s: Score) returns (r: Score)
    requires s.count == |s.log| && s.count > 0
    ensures r.log == s.log[..|s.log| - 1]
    ensures r.count == |r.log|
  {
    r := s;
    // ? assert s.log != [];
    r := s.(count := s.count - 1, log := s.log[..|s.log| - 1]);   // ◀ W1
  }
}
