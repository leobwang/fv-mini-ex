/* Guide for M167 (Snapshot read visibility).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/14_transactions_and_recovery/M167_snapshot_read_visibility/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny M167` runs every experiment and
    prints what it says. To try a SKELETON checkpoint, copy problem.dfy, edit the copy and run
    `tools/check-file <copy>` on it.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (thermometer logs, not versions).
Assumed: Dafny basics (methods, `requires`/`ensures`, `while` loops with invariants, sequences,
datatypes with destructors and discriminators).
*/
module M167Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A thermometer log s: seq<Reading>, oldest first. Each entry is Got(temp), a reading in degrees,
  // or Missing, when the sensor sent nothing. Only Got has a field temp, so s[i].temp may be read
  // only where s[i].Got? is known. Warm(s, i): entry i is a reading above 20 degrees. Rising(s):
  // the readings that are there strictly increase along the log (Missing entries may sit
  // anywhere). Warm is compiled (code may call it); its requires keeps s[i] in range.
  datatype Reading = Missing | Got(temp: int)

  predicate Warm(s: seq<Reading>, i: nat)
    requires i < |s|
  {
    s[i].Got? && s[i].temp > 20
  }

  predicate Rising(s: seq<Reading>) {
    forall a, b :: 0 <= a < b < |s| && s[a].Got? && s[b].Got? ==> s[a].temp < s[b].temp
  }

  // ==== Part R ===============================================================================

  // R1 · the discriminator guard `r.Got? && …` changes the GOAL: a destructor r.temp adds the
  // goal r.Got? (the constructor that has the field), and `A && B` checks B knowing A. Without
  // the guard the file is rejected (the probe below). A predicate whose body starts with the
  // guard (Warm) gives the same fact wherever it is known to hold, so after `if Warm(s, i)` the
  // code may read s[i].temp; after the `if`, where s[i] may be Missing, it may not.
  predicate R1_Freezing(r: Reading) {
    r.Got? && r.temp < 0
  }

  // ? predicate R1_Unguarded(r: Reading) { r.temp < 0 }

  method R1_use(s: seq<Reading>, i: nat) returns (t: int)
    requires i < |s|
  {
    t := 0;
    if Warm(s, i) {
      // ? assert s[i].Got?;
      t := s[i].temp;
    }
    // ? t := s[i].temp;
  }

  // R2 · a backward `while i > 0` with `i := i - 1;` first changes the GOAL LIST. In the body,
  // after the decrement, 0 <= i < |s| is known from the guard, so s[i] is the entry being looked
  // at. After the loop the verifier knows only the invariants and "not i > 0", that is i <= 0:
  // the bound invariant 0 <= i is what makes that i == 0, when a goal needs i == 0 (R2_down).
  // (Dafny infers i <= |s| by itself here: i only goes down from |s|. It does not infer 0 <= i.)
  method R2_down(s: seq<Reading>) returns (i: int)
    ensures i == 0
  {
    i := |s|;
    while i > 0
      invariant 0 <= i <= |s|                                             // ◀ R2
    {
      // ? assert 0 <= i - 1 < |s|;
      i := i - 1;
      // ? assert 0 <= i < |s|;
    }
  }

  // The bound's other job: a nat argument. Warm's i is a nat, so a formula that passes it a j
  // known only to satisfy i <= j is rejected while i may be negative. This loop has NO bound
  // invariant, so after it i <= 0 is all that is known.
  method R2_nat(s: seq<Reading>)
  {
    var i := |s|;
    while i > 0
    {
      i := i - 1;
    }
    // ? assert forall j :: i <= j < |s| && Warm(s, j) ==> s[j].Got?;
    // ? assert forall j :: 0 <= j && i <= j < |s| && Warm(s, j) ==> s[j].Got?;
  }

  // R3 · the scanned-suffix invariant `forall j :: i <= j < |s| ==> !Warm(s, j)` changes the GOAL
  // LIST: "every entry already looked at, s[i..], failed the test". One pass keeps it: the entry
  // just looked at (the new i) failed, and the rest was covered at the old i, i + 1. After the
  // loop i <= 0, so it covers the whole log, which is what "none found" means.
  method R3_none(s: seq<Reading>) returns (any: bool)
    ensures !any ==> forall j :: 0 <= j < |s| ==> !Warm(s, j)
  {
    var i := |s|;
    while i > 0
      invariant 0 <= i <= |s|
      invariant forall j :: i <= j < |s| ==> !Warm(s, j)                  // ◀ R3
    {
      i := i - 1;
      // ? assert forall j :: i + 1 <= j < |s| ==> !Warm(s, j);
      if Warm(s, i) {
        return true;
      }
      // ? assert forall j :: i <= j < |s| ==> !Warm(s, j);
    }
    return false;
  }

  // R4 · `return e;` inside the loop, under an `exists k :: …` ensures, changes the GOAL LIST: it
  // ends the path, so every ensures is a goal right there, with the context of that point (the
  // invariants at the old i, the decrement, the `if` test). The verifier never invents a witness
  // for an exists: it tries the terms already in the proof that match the quantifier's body. Here
  // that body is Warm(s, k), so the term Warm(s, i) must be in the proof. A test written out
  // (s[i].Got? && s[i].temp > 20) is the same fact but not that term: assert Warm(s, i) names it.
  // Calling Warm(s, i) as the test (R4_last) names it too, and then no step is needed; that route
  // is open only while the predicate is compiled: a ghost predicate cannot be the test of an `if`
  // whose branch returns.
  method R4_any(s: seq<Reading>) returns (found: bool)
    ensures found ==> exists k :: 0 <= k < |s| && Warm(s, k)
  {
    var i := |s|;
    while i > 0
      invariant 0 <= i <= |s|
    {
      i := i - 1;
      if s[i].Got? && s[i].temp > 20 {
        // ? assert exists k :: 0 <= k < |s| && Warm(s, k);
        assert Warm(s, i);                                                // ◀ R4
        return true;
      }
    }
    return false;
  }

  // The last match, found with the test Warm(s, i): the witness is in the proof, and the
  // scanned-suffix invariant (R3) says nothing after i matches. Nothing is known about the entries
  // BEFORE i, and the ensures needs nothing about them.
  method R4_last(s: seq<Reading>) returns (found: bool, t: int)
    ensures found ==> exists k :: 0 <= k < |s| && Warm(s, k) && s[k].temp == t
                        && forall j :: k < j < |s| ==> !Warm(s, j)
  {
    var i := |s|;
    while i > 0
      invariant 0 <= i <= |s|
      invariant forall j :: i <= j < |s| ==> !Warm(s, j)
    {
      i := i - 1;
      if Warm(s, i) {
        // ? assert exists k :: 0 <= k < |s| && Warm(s, k) && s[k].temp == s[i].temp;
        // ? assert forall j :: i < j < |s| ==> !Warm(s, j);
        // ? assert forall j :: 0 <= j < i ==> !Warm(s, j);
        return true, s[i].temp;
      }
    }
    return false, 0;
  }

  // R5 · a pairwise order precondition `requires Rising(s)` changes the CONTEXT: for every two
  // positions a < b whose entries are both readings, s[a].temp < s[b].temp. The verifier uses it
  // at the positions already in the goal, with no step, so "i is the LAST warm position" becomes
  // "s[i] has the LARGEST warm temperature": a warm j before i is smaller, and there is none after.
  lemma R5_largest(s: seq<Reading>, i: nat)
    requires Rising(s)                                                    // ◀ R5
    requires i < |s| && Warm(s, i)
    requires forall j :: i < j < |s| ==> !Warm(s, j)
    ensures forall j :: 0 <= j < |s| && Warm(s, j) ==> s[j].temp <= s[i].temp
  {
    // ? assert forall j :: 0 <= j < i && Warm(s, j) ==> s[j].temp < s[i].temp;
  }

  // ==== Part W ===============================================================================

  // W1 · R3 + R4 + R5, mirrored: the COOLEST warm reading of a rising log. This time the scan
  // runs FORWARD from the oldest end and stops at the first warm entry, so the scanned part is
  // the PREFIX s[..i], the test comes before the increment, and Rising makes the first warm
  // entry the coolest one (R5), with no step in the body. The mirror of R2's remark: here Dafny
  // infers 0 <= i (i only goes up from 0), but not i <= |s|, which Warm(s, j) in the prefix
  // invariant needs (j < i <= |s|).
  method W1_coolestWarm(s: seq<Reading>) returns (found: bool, t: int)
    requires Rising(s)                                                    // ◀ W1
    ensures found ==> exists k :: 0 <= k < |s| && Warm(s, k) && s[k].temp == t
                        && forall j :: 0 <= j < |s| && Warm(s, j) ==> t <= s[j].temp
  {
    var i := 0;
    while i < |s|
      invariant 0 <= i <= |s|
      invariant forall j :: 0 <= j < i ==> !Warm(s, j)                    // ◀ W1
    {
      if Warm(s, i) {
        return true, s[i].temp;
      }
      i := i + 1;
    }
    return false, 0;
  }
}
