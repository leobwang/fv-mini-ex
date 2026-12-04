/* Guide for M155 (LSM read path: newest run wins).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/13_storage_engines_and_indexes/M155_lsm_read_path/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny M155` runs every experiment and
    prints what it says. `tools/check-file <file>.dfy` on any other .dfy file (a scratch copy of
    problem.dfy for a checkpoint experiment) runs `./check --scratch`: the verifier with the
    learner's settings, no spec check.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a list of numbers, not runs).
Assumed: Dafny basics (methods, lemmas, `requires`/`ensures`, `while` loops, sequences and
slices, datatypes and `match`, maps and `k in m`).
*/
module M155Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // FirstBig(s): the first element of s above 100, or -1 if there is none. It is defined from
  // the front: look at s[0], and only if it is not big, at the rest s[1..].
  ghost function FirstBig(s: seq<int>): int
  { if |s| == 0 then -1 else if s[0] > 100 then s[0] else FirstBig(s[1..]) }

  // Lockers, numbered by int. A notice about a locker is Assign(owner) or Vacate. A roster maps
  // each assigned locker to its owner; Patch lays a batch of notices over a roster.
  datatype Notice = Assign(owner: int) | Vacate

  ghost function Patch(roster: map<int, int>, notes: map<int, Notice>): map<int, int>
  {
    map x | x in roster.Keys + notes.Keys && !(x in notes && notes[x].Vacate?) ::
      if x in notes then notes[x].owner else roster[x]
  }

  // ==== Part R ===============================================================================

  // R1 · a function defined from the front, applied to a suffix `F(s[i..])`, changes the
  // CONTEXT with no step: it unfolds one level, to s[i] and F(s[i + 1..]). `s[0..]` is s,
  // `s[|s|..]` is empty (so F of it is the base case), and a slice of a slice is known
  // element-wise and as a whole. What F(s) has to do with F(s[i..]) for i > 1 is NOT known.
  method R1_unfold(s: seq<int>, i: nat)
    requires 0 < i < |s|
  {
    // ? assert FirstBig(s[i..]) == (if s[i] > 100 then s[i] else FirstBig(s[i + 1..]));
    // ? assert s[0..] == s;
    // ? assert FirstBig(s[|s|..]) == -1;
    // ? assert s[1..][i - 1] == s[i];
    // ? assert s[1..][i - 1..] == s[i..];
    // ? assert FirstBig(s) == FirstBig(s[i..]);
  }

  // R2 · a recursive lemma call on a smaller instance changes the CONTEXT: it is the induction
  // hypothesis. Here the index i shrinks with the sequence, so s[i] of the whole is s[1..][i - 1]
  // of the rest, and the call's requires follow from the caller's. Dafny does NOT find this
  // induction by itself. It does find AllSmall's (one sequence, no index), whose body is empty.
  lemma FirstAt(s: seq<int>, i: nat)
    requires i < |s| && s[i] > 100
    requires forall j :: 0 <= j < i ==> s[j] <= 100
    ensures FirstBig(s) == s[i]
  {
    if i > 0 {
      // ? assert FirstBig(s) == FirstBig(s[1..]);
      // ? FirstAt(s[1..], i);
      FirstAt(s[1..], i - 1);                              // ◀ R2
    }
  }

  lemma AllSmall(s: seq<int>)
    requires forall j :: 0 <= j < |s| ==> s[j] <= 100
    ensures FirstBig(s) == -1
  {
  }

  // R3 · a map comprehension `map x | x in A && P(x) :: E(x)` changes the CONTEXT with no step:
  // at any key k, `k in` it is exactly `k in A && P(k)`, and its value at k is E(k). So for
  // Patch, every case at one locker is known: an Assign sets it, a Vacate removes it, and a
  // locker the notes do not mention keeps its roster entry. The size of the map is not known.
  method R3_patch(roster: map<int, int>, notes: map<int, Notice>, k: int)
  {
    // ? assert k in notes && notes[k].Assign? ==> k in Patch(roster, notes) && Patch(roster, notes)[k] == notes[k].owner;
    // ? assert k in notes && notes[k].Vacate? ==> k !in Patch(roster, notes);
    // ? assert k !in notes ==> (k in Patch(roster, notes) <==> k in roster);
    // ? assert k !in notes && k in roster ==> Patch(roster, notes)[k] == roster[k];
    // ? assert k in roster ==> k in Patch(roster, notes);
    // ? assert |Patch(roster, notes)| <= |roster| + |notes|;
  }

  // R4 · `invariant forall j :: 0 <= j < i ==> Q(s[j])` ("nothing found so far") changes the
  // GOAL LIST: it holds at i = 0 with nothing to check, and a pass that does not stop keeps it
  // for j = i. It is what a lemma like FirstAt requires of the part already read. The bound
  // `i <= |s|` is needed too: without it s[j] may be out of range inside the invariant.
  method R4_none_yet(s: seq<int>) returns (r: int)
    ensures r > 100 ==> r == FirstBig(s)
  {
    var i := 0;
    while i < |s|
      invariant i <= |s|
      invariant forall j :: 0 <= j < i ==> s[j] <= 100     // ◀ R4
    {
      if s[i] > 100 {
        FirstAt(s, i);
        return s[i];
      }
      i := i + 1;
    }
    return -1;
  }

  // R5 · a lemma call `L(x);` changes the CONTEXT: L's requires at x become goals there, and its
  // ensures at x become known after it. Before the call the fact is not known.
  method R5_call(s: seq<int>, i: nat) returns (r: int)
    requires i < |s| && s[i] > 100
    requires forall j :: 0 <= j < i ==> s[j] <= 100
    ensures r == FirstBig(s)
  {
    // ? assert FirstBig(s) == s[i];
    FirstAt(s, i);                                         // ◀ R5
    return s[i];
  }

  // R6 · `return e;` inside a loop changes the GOAL LIST: it ends the method, so every ensures is
  // a goal there, and the invariant is not checked on that pass. Without the return, control
  // falls through to `i := i + 1` with s[i] big, and "nothing found so far" breaks.
  method R6_exit(s: seq<int>) returns (r: int)
    ensures r > 100 ==> r == FirstBig(s)
  {
    var i := 0;
    while i < |s|
      invariant i <= |s|
      invariant forall j :: 0 <= j < i ==> s[j] <= 100
    {
      if s[i] > 100 {
        FirstAt(s, i);
        return s[i];                                       // ◀ R6
      }
      i := i + 1;
    }
    return -1;
  }

  // ==== Part W ===============================================================================

  // W1 · R4 + R5 + R6: the first big element, reading s from the front. The invariant records
  // that nothing big was read; each exit calls the lemma that turns that into a fact about
  // FirstBig: FirstAt at the return inside the loop, AllSmall after it (i = |s| there).
  method W1_first_big(s: seq<int>) returns (r: int)
    ensures r == FirstBig(s)
  {
    var i := 0;
    while i < |s|
      invariant i <= |s|
      invariant forall j :: 0 <= j < i ==> s[j] <= 100     // ◀ W1
    {
      if s[i] > 100 {
        FirstAt(s, i);
        return s[i];
      }
      i := i + 1;
    }
    AllSmall(s);                                           // ◀ W1
    return -1;
  }
}
