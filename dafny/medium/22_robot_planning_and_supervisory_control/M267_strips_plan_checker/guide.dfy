/* Guide for M267 (STRIPS plan validator).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/22_robot_planning_and_supervisory_control/M267_strips_plan_checker/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny M267` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a battery and its charge
steps, not facts and actions).
Assumed: Dafny basics (methods, lemmas, `requires`/`ensures`, datatypes, sequences and slices,
`for` loops with invariants).
*/
module M267Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A robot's battery starts with charge c0; step j of a mission changes it by ds[j] (negative =
  // drain). Charge(c0, ds) is the charge after all of ds. Powered(c0, ds): no step drains more
  // than the charge left before it. AllPos(s): every element of s is positive. All three peel off
  // the LAST element, as the exercise's recursive definitions do, and all three are ghost: specs,
  // invariants and asserts may use them, code may not.
  ghost function Charge(c0: int, ds: seq<int>): int
  {
    if |ds| == 0 then c0 else Charge(c0, ds[..|ds| - 1]) + ds[|ds| - 1]
  }

  ghost predicate Powered(c0: int, ds: seq<int>)
  {
    |ds| == 0 || (Powered(c0, ds[..|ds| - 1]) && 0 <= Charge(c0, ds[..|ds| - 1]) + ds[|ds| - 1])
  }

  ghost predicate AllPos(s: seq<int>)
  {
    |s| == 0 || (AllPos(s[..|s| - 1]) && s[|s| - 1] > 0)
  }

  // Outcome: how a mission ended (R3): Done, Stalled at step `at`, or Short of its target.
  datatype Outcome = Done | Stalled(at: nat) | Short

  // ==== Part R ===============================================================================

  // R1 · set operators `A - B`, `A + B`, `A <= B` change the CONTEXT: membership in the result is
  // known element by element, with no step. `A <= B` (subset) means every element of A is in B.
  // The probes ask about a tool rack (a set of tool numbers) after t := (rack - taken) + back: a
  // tool that comes back is on the rack even if it was also taken, because the union comes last.
  method R1_sets(rack: set<nat>, taken: set<nat>, back: set<nat>)
  {
    var t := (rack - taken) + back;
    // ? assert back <= t;
    // ? assert rack - taken <= t;
    // ? assert rack <= t;
    // ? assert forall x :: x in taken && x in back ==> x in t;
    // ? assert forall x :: x in taken && x !in back ==> x !in t;
  }

  // R2 · `assert s[..k + 1][..k] == s[..k];` changes the CONTEXT. A definition that peels off the
  // last element unfolds on s[..k + 1] only once the verifier knows "s[..k + 1] without its last
  // element is s[..k]". The assert makes it compare the two element by element (extensionality).
  lemma R2_unfold(c0: int, ds: seq<int>, k: nat)
    requires k < |ds|
    ensures Powered(c0, ds[..k + 1]) <==> Powered(c0, ds[..k]) && 0 <= Charge(c0, ds[..k]) + ds[k]
  {
    assert ds[..k + 1][..k] == ds[..k];   // ◀ R2
  }

  // R3 · returning a datatype value `Stalled(i)` changes the CONTEXT: afterwards the verifier
  // knows the discriminator o.Stalled?, the field o.at == i, and that o is no other constructor.
  // An `ensures o.Stalled? ==> …` may then read o.at (the guard makes the field legal).
  method R3_outcome(i: nat) returns (o: Outcome)
    ensures o.Stalled? ==> o.at == i
    ensures !o.Done?
  {
    o := Stalled(i);
    // ? assert o.Stalled? && o.at == i;
    // ? assert !o.Short?;
  }

  // R4 · a recursive lemma call changes the CONTEXT: the call on the shorter sequence
  // s[..|s| - 1] is the induction hypothesis, and its ensures becomes known at that argument.
  // {:induction false} switches off Dafny's own induction, so the call is needed. Two more steps
  // bridge the slices: "the first k of s[..|s| - 1] are the first k of s", and, when k == |s|,
  // "s[..k] is s".
  lemma {:induction false} R4_prefix(s: seq<int>, k: nat)
    requires k <= |s|
    ensures AllPos(s) ==> AllPos(s[..k])
  {
    if k < |s| {
      assert s[..|s| - 1][..k] == s[..k];   // ◀ R4
      R4_prefix(s[..|s| - 1], k);           // ◀ R4
    } else {
      assert s[..k] == s;                   // ◀ R4
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R2 + a scan: the first step where the battery runs out, carrying the charge in a
  // variable c (code may not call the ghost Charge).
  //   invariants: c is the charge after the part already scanned; that part is Powered;
  //   in the body: unfold the definitions one element (R2), then return i if step i would drain
  //   more than c.
  method W1_firstEmpty(c0: int, ds: seq<int>) returns (k: nat)
    ensures k <= |ds|
    ensures Powered(c0, ds[..k])
    ensures k < |ds| ==> Charge(c0, ds[..k]) + ds[k] < 0
  {
    var c := c0;
    for i := 0 to |ds|
      invariant c == Charge(c0, ds[..i])     // ◀ W1
      invariant Powered(c0, ds[..i])         // ◀ W1
    {
      assert ds[..i + 1][..i] == ds[..i];    // ◀ W1
      if c + ds[i] < 0 { return i; }
      c := c + ds[i];
    }
    return |ds|;
  }

  // W2 · R2 + R4: decide AllPos(s) with a scan. At the early return, the scanned part is
  // AllPos but element i is not, so s[..i + 1] is not AllPos; R4 at k = i + 1 turns that into
  // "s is not AllPos". After the loop, s[..|s|] must become s.
  method W2_allPos(s: seq<int>) returns (ok: bool)
    ensures ok <==> AllPos(s)
  {
    for i := 0 to |s|
      invariant AllPos(s[..i])                 // ◀ W2
    {
      assert s[..i + 1][..i] == s[..i];        // ◀ W2
      if s[i] <= 0 {
        // ? assert !AllPos(s[..i + 1]);
        // ? assert !AllPos(s);
        R4_prefix(s, i + 1);                   // ◀ W2
        return false;
      }
    }
    // ? assert AllPos(s[..|s|]);
    // ? assert AllPos(s);
    assert s[..|s|] == s;                      // ◀ W2
    return true;
  }
}
