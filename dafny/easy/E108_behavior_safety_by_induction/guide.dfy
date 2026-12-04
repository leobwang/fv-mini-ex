/* Guide for E108 (Safe on every behavior).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E108_behavior_safety_by_induction/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny E108` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: the entries combined, on objects that are not the exercise's (a counter that counts by 2).
Assumed: Dafny basics (lemmas with `requires`/`ensures`, `if`, sequences, `ghost predicate`,
`opaque` and `reveal`).
*/
module E108Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A run of a counter: r: seq<int> lists its values over time, r[0] first. Up2(r): every value
  // is the one before it plus 2. Like IsBehavior, it is a forall over consecutive pairs.
  ghost predicate Up2(r: seq<int>) {
    forall k :: 0 <= k < |r| - 1 ==> r[k + 1] == r[k] + 2
  }

  // Even(x): x is even. It is opaque: outside the three lemmas below, which reveal it, nothing
  // about Even is known, so a proof can use only what these lemmas say.
  opaque ghost predicate Even(x: int) { x % 2 == 0 }

  lemma EvenZero()
    ensures Even(0)
  {
    reveal Even();
  }

  lemma EvenPlus2(x: int)
    requires Even(x)
    ensures Even(x + 2)
  {
    reveal Even();
  }

  lemma EvenNotOne(x: int)
    requires Even(x)
    ensures x != 1
  {
    reveal Even();
  }

  // ==== Part R ===============================================================================

  // R1 · a recursive lemma call at a smaller index, `L(r, k - 1);`, changes the CONTEXT: L's
  // ensures at k - 1 becomes known (the induction hypothesis), together with the requires at
  // k - 1, which the call must prove. With `if k > 0` around it, k - 1 is a valid index and
  // smaller than k, so the call terminates. The forall in Up2 already gives the link between
  // r[k - 1] and r[k], with no step. Dafny's automatic induction does not supply this
  // hypothesis here: it comes only from the call.
  lemma R1_GrowsAt(r: seq<int>, k: int)
    requires Up2(r) && 0 <= k < |r|
    ensures r[k] >= r[0]
  {
    if k > 0 {
      // ? assert r[k] == r[k - 1] + 2;
      // ? assert r[k - 1] >= r[0];
      R1_GrowsAt(r, k - 1);                 // ◀ R1
    }
  }

  // R2 · calling a given lemma, `EvenPlus2(x);`, changes the CONTEXT: its requires at x is a
  // goal at the call, and its ensures at x is known after it. For an opaque predicate such
  // calls are the only source of facts, so each call's requires must come from an earlier call.
  lemma R2_calls()
    ensures Even(4)
  {
    // ? assert Even(0);
    EvenZero();                             // ◀ R2
    EvenPlus2(0);                           // ◀ R2
    EvenPlus2(2);
  }

  // R3 · `forall k | R(k) ensures Q(k) { … }` (a forall statement) changes the CONTEXT: its body
  // proves Q(k) for an arbitrary k with R(k), using any lemma calls at k, and afterwards
  // `forall k :: R(k) ==> Q(k)` is known. With more than one statement in the body, the
  // `ensures` is what says which fact to conclude.
  lemma R3_forall(r: seq<int>)
    requires forall k :: 0 <= k < |r| ==> Even(r[k])
    ensures forall k :: 0 <= k < |r| ==> r[k] + 2 != 1
  {
    forall k | 0 <= k < |r| ensures r[k] + 2 != 1 {
      EvenPlus2(r[k]);                      // ◀ R3
      EvenNotOne(r[k] + 2);                 // ◀ R3
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 + R3: a counter that starts at 0 and adds 2 at every tick is never 1.
  // "Never 1" does not carry from one value to the next (a counter at -1 is not 1, and the next
  // value is), so the induction carries Even instead, and EvenNotOne turns Even into "not 1".
  //   W1_EvenAt: Even at every index, by induction on k (R1), from EvenZero and EvenPlus2 (R2);
  //   W1_NeverOne: one forall statement, calling W1_EvenAt and then EvenNotOne at k (R3).
  ghost predicate Run0(r: seq<int>) { |r| >= 1 && r[0] == 0 && Up2(r) }

  lemma W1_EvenAt(r: seq<int>, k: int)
    requires Run0(r) && 0 <= k < |r|
    ensures Even(r[k])
  {
    if k == 0 {
      EvenZero();                           // ◀ W1
    } else {
      // ? assert Even(r[k - 1]);
      W1_EvenAt(r, k - 1);                  // ◀ W1
      EvenPlus2(r[k - 1]);                  // ◀ W1
    }
  }

  lemma W1_NeverOne(r: seq<int>)
    requires Run0(r)
    ensures forall k :: 0 <= k < |r| ==> r[k] != 1
  {
    forall k | 0 <= k < |r| ensures r[k] != 1 {
      W1_EvenAt(r, k);                      // ◀ W1
      EvenNotOne(r[k]);                     // ◀ W1
    }
  }
}
