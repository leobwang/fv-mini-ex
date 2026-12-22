/* Guide for M244 (Wait queue never loses a wakeup).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/20_processes_and_scheduling/M244_lost_wakeup_wait_queue/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny M244` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on a property of a different shape (a count along a run, not an
invariant).
Assumed: Dafny basics (datatypes and update syntax `d.(f := v)`, ghost predicates, lemmas,
recursive lemma calls, sequences).
*/
module M244Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // An electric kettle as a state machine. pc is the phase it is in, water says it holds water,
  // hot says the element is on, boils counts how many times it has been heated. Three steps:
  // Fill (Empty -> Filled, water in), Heat (Filled -> Heating, element on, one more boil) and
  // Pour (Heating -> Empty, water out, element off). KNext is "some step", and KTrace(t) is a run:
  // t[0] satisfies KInit and every two neighbours are one KNext step apart.
  // The safety property is Dry: the element is never on without water.
  // KInv is Dry plus one fact about the phase: at Filled there is water.
  datatype KPc = Empty | Filled | Heating
  datatype K = K(pc: KPc, water: bool, hot: bool, boils: nat)

  ghost predicate KInit(k: K) { k == K(Empty, false, false, 0) }
  ghost predicate Fill(k: K, k': K) { k.pc == Empty && k' == k.(pc := Filled, water := true) }
  ghost predicate Heat(k: K, k': K)
  {
    k.pc == Filled && k' == k.(pc := Heating, hot := true, boils := k.boils + 1)
  }
  ghost predicate Pour(k: K, k': K)
  {
    k.pc == Heating && k' == k.(pc := Empty, water := false, hot := false)
  }
  ghost predicate KNext(k: K, k': K) { Fill(k, k') || Heat(k, k') || Pour(k, k') }
  ghost predicate KTrace(t: seq<K>)
  {
    |t| > 0 && KInit(t[0]) && forall j :: 0 <= j < |t| - 1 ==> KNext(t[j], t[j + 1])
  }
  ghost predicate Dry(k: K) { k.hot ==> k.water }
  ghost predicate KInv(k: K) { Dry(k) && (k.pc == Filled ==> k.water) }

  // ==== Part R ===============================================================================

  // R1 · a fact about the pc changes the CONTEXT. Dry alone is not kept by a step: Heat from a
  // Filled kettle without water would switch the element on dry. No run reaches that state, but
  // Dry does not say so. Adding "at Filled there is water" rules it out, and then every step
  // keeps Dry. Dafny splits KNext into its three steps and checks each by itself. When the fact
  // is missing, the error's related location is Dry's body: the property a step BROKE, not the
  // fact that is missing.
  lemma R1_strengthen(k: K, k': K)
    requires Dry(k) && KNext(k, k')
    requires k.pc == Filled ==> k.water     // ◀ R1
    ensures Dry(k')
  {
    // ? assert Heat(k, k') ==> k'.hot;
    // ? assert k.water;
  }

  // R2 · a recursive call on k - 1 changes the CONTEXT: it is the induction hypothesis, KInv at
  // t[k - 1]. KTrace already links t[k - 1] to t[k] by KNext, so with the hypothesis Dafny
  // checks the last step by itself (R1's argument). At k == 0, KInit gives KInv with no step.
  // Dafny does not do this induction on its own: without the call, every conjunct of KInv fails.
  lemma R2_trace(t: seq<K>, k: nat)
    requires KTrace(t) && k < |t|
    ensures KInv(t[k])
  {
    if k > 0 {
      // ? assert KNext(t[k - 1], t[k]);
      R2_trace(t, k - 1);       // ◀ R2
    }
  }

  // R3 · `forall k | R(k) { L(k); }` changes the CONTEXT: L's ensures at every k in R becomes
  // known, here Dry at every index. The body is a single lemma call, so the statement needs no
  // `ensures`. With an empty body it concludes nothing, and Dafny also warns that it found no
  // trigger (a warning, so the checker fails).
  lemma R3_all(t: seq<K>)
    requires KTrace(t)
    ensures forall k :: 0 <= k < |t| ==> Dry(t[k])
  {
    forall k | 0 <= k < |t| {
      R2_trace(t, k);           // ◀ R3
    }
  }

  // R4 · `assert P(t);` at a concrete t changes the CONTEXT: it puts a witness of
  // `exists t :: P(t) && ...` into the proof. Dafny never invents the run itself. With the
  // states written as literals, it checks each KNext link by itself, since KNext is a plain
  // disjunction with no hidden parameter. A run that skips a step fails, with the related
  // location KTrace's forall.
  lemma R4_witness()
    ensures exists t: seq<K> :: KTrace(t) && t[|t| - 1].hot
  {
    var k0 := K(Empty, false, false, 0);
    var k1 := K(Filled, true, false, 0);
    var k2 := K(Heating, true, true, 1);
    // ? assert KNext(k1, k2);
    // ? assert KTrace([k0, k2]);
    assert KTrace([k0, k1, k2]);    // ◀ R4
  }

  // ==== Part W ===============================================================================

  // W1 · R2 + R3 for a count along a run instead of an invariant: after k steps the kettle has
  // boiled at most k times. The induction (R2) carries the bound from index k - 1 to index k;
  // the forall statement (R3) collects it over every index.
  lemma W1_bound(t: seq<K>, k: nat)
    requires KTrace(t) && k < |t|
    ensures t[k].boils <= k
  {
    if k > 0 {
      W1_bound(t, k - 1);     // ◀ W1
    }
  }

  lemma W1_all(t: seq<K>)
    requires KTrace(t)
    ensures forall k :: 0 <= k < |t| ==> t[k].boils <= k
  {
    forall k | 0 <= k < |t| {
      W1_bound(t, k);         // ◀ W1
    }
  }
}
