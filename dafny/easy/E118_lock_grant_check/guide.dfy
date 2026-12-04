/* Guide for E118 (Lock grant check).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E118_lock_grant_check/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny E118` runs every experiment and prints what it says.
  - To try a SKELETON checkpoint of the exercise, make a copy of problem.dfy with your body in it
    and run `tools/check-file <copy>`.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: the entries combined, on objects that are not the exercise's (sensor readings).
Assumed: Dafny basics (methods, `requires`/`ensures`, `if` statements, sequences `s[i]`, `|s|`,
datatypes, `forall`/`exists` in specifications).
*/
module E118Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Sensor readings. r: seq<(nat, int)> is a list of pairs (sensor, value): sensor number `sensor`
  // reported temperature `value`. A pair type (A, B) is built in: no datatype needed.

  // ==== Part R ===============================================================================

  // R1 · a pair `(a, b)` of type `(A, B)`, read with `p.0` and `p.1`, changes the CONTEXT:
  // `(a, b).0 == a` and `(a, b).1 == b` are known with no step. In a sequence of pairs, `r[i].1`
  // is the second component of entry i; the index `r[i]` adds the goal 0 <= i < |r|.
  lemma R1_pairs(r: seq<(nat, int)>) {
    // ? assert (7, -2).0 == 7 && (7, -2).1 == -2;
    // ? var v := r[0].1;
    // ? var v := if |r| > 0 then r[0].1 else 0;
  }

  // R2 · `invariant forall j :: 0 <= j < i && Q(s[j]) ==> P(s[j])` (a prefix invariant with a
  // filter) changes the GOAL LIST: "every entry scanned so far that Q selects passes". It holds at
  // i = 0 (nothing scanned), one pass keeps it when entry i passes or is not selected, and after
  // the loop, at i = |s|, it is the fact about the whole sequence. Without it the verifier forgets
  // what the loop checked. Entries the filter skips may be anything: here entries equal to `skip`.
  method R2_PositiveExcept(s: seq<int>, skip: int) returns (ok: bool)
    ensures ok ==> forall j :: 0 <= j < |s| && s[j] != skip ==> s[j] > 0
  {
    for i := 0 to |s|
      invariant forall j :: 0 <= j < i && s[j] != skip ==> s[j] > 0   // ◀ R2
    {
      if s[i] != skip && s[i] <= 0 {
        return false;
      }
      // ? assert forall j :: 0 <= j < i ==> s[j] > 0;
    }
    return true;
  }

  // R3 · `return` inside a loop (an early exit) changes the GOAL LIST: the method ends there, so
  // every `ensures` is a goal at that point, with the invariant (about j < i) and the test (about
  // i) known; the invariant need not hold for i + 1. Together they say "i is the FIRST failing
  // entry", and the term s[i] in the test is the witness an `exists` goal needs. Without the
  // exit the loop goes on, and the prefix invariant is not kept past the failing entry.
  method R3_HasNegative(s: seq<int>) returns (found: bool)
    ensures found ==> exists j :: 0 <= j < |s| && s[j] < 0 && (forall k :: 0 <= k < j ==> s[k] >= 0)
    ensures !found ==> forall j :: 0 <= j < |s| ==> s[j] >= 0
  {
    for i := 0 to |s|
      invariant forall j :: 0 <= j < i ==> s[j] >= 0
    {
      if s[i] < 0 {
        // ? assert forall j :: 0 <= j < i ==> s[j] >= 0;
        // ? assert exists j :: 0 <= j < |s| && s[j] < 0;
        // ? assert forall j :: 0 <= j < i + 1 ==> s[j] >= 0;
        return true;   // ◀ R3
      }
    }
    return false;
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 + R3: is every reading at most `limit`? If not, which sensor sent the FIRST
  // reading over it? ok answers the first question as an iff; who answers the second, as the
  // sensor of a witness entry j with every entry before j in range.
  method W1_FirstHot(r: seq<(nat, int)>, limit: int) returns (ok: bool, who: nat)
    ensures ok <==> (forall j :: 0 <= j < |r| ==> r[j].1 <= limit)
    ensures !ok ==> (exists j :: 0 <= j < |r| && r[j].0 == who && r[j].1 > limit &&
                       (forall k :: 0 <= k < j ==> r[k].1 <= limit))
  {
    for i := 0 to |r|
      invariant forall k :: 0 <= k < i ==> r[k].1 <= limit   // ◀ W1
    {
      if r[i].1 > limit {
        return false, r[i].0;                                 // ◀ W1
      }
    }
    // ? assert forall j :: 0 <= j < |r| ==> r[j].1 <= limit;
    return true, 0;
  }
}
